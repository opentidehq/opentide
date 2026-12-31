//! The induction over a tidy template: the row filled with any arguments is read
//! wherever it is read filled with their names, and has the same value.

use opentide_semantics::canonical::{get, needs_case};
use opentide_semantics::env::{Ask, Env, Fate, Scope, Stop, each, taken};
use opentide_semantics::equation::saying;
use opentide_semantics::form::{self, all_of, only, readers};
use opentide_semantics::formed::{admits, must_agree};
use opentide_semantics::function::call;
use opentide_semantics::json as formal;
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{World, arguments, first_case, over_elements, pred, reply, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{
    inner_of, lemma_arguments, lemma_call, lemma_case, lemma_pred, nth_argument, nth_pred, nth_term,
};
use opentide_semantics::test::{compare, compared_with, test};
use opentide_semantics::truth::{all, any};
use opentide_semantics::value::{Text, Value, listed};
use opentide_semantics::words::{Depends, OnFailure, Repeats, Word as _};
use vstd::prelude::*;

use super::alike::{
    holds_a_part, lemma_call_alike, lemma_call_ok, lemma_function_alike, lemma_part_named,
    lemma_read_safe, moving, options_alike, same_but_inner,
};
use super::node::{
    lemma_case_items, lemma_items, lemma_node, lemma_part, lemma_plain_unnamed, lemma_pred_items,
    lemma_readers, lemma_referred, lemma_tidy_unnamed, node_is, unnamed,
};
use super::shape::{Source, lemma_clean, sources};
use super::{
    Shape, Spot, elsewhere, filled_items, filled_with, inside, may_bind, pred_shape, reference,
    references, referred, spot_of, term_shape, tidy_at,
};
use crate::fill::{Hole, breadth, count, count_to, hole_of, part, parts};
use crate::made::{lemma_one, one, plainly};
use crate::told::lemma_each;

/// The names of keys and words, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

mod boxes;
mod calls;
mod predicates;

use boxes::lemma_box_term;
use calls::lemma_call_term;
use predicates::{
    lemma_connective, lemma_literal_pred, lemma_of_one, lemma_of_term, lemma_quantified_pred,
    lemma_test_pred,
};

verus! {

/// A draft's row and the row alone, with what both are asked about.
pub ghost struct Case {
    /// The world of the draft.
    pub w: World,
    /// The world of the row alone.
    pub row: World,
    /// The arguments as they are written.
    pub of: Seq<formal::Json>,
    /// Where the draft has its arguments.
    pub at: Scope,
    /// The scopes in which the arguments have their values besides those that
    /// differ in nothing else: what the elements they read hold.
    pub keep: spec_fn(Scope) -> bool,
    /// The values of the arguments.
    pub args: Seq<Value>,
}

/// Whether a scope differs from the one of the arguments in elements that none
/// of them reads, and holds what those that they read hold.
pub open spec fn kept(here: Scope, at: Scope, keep: spec_fn(Scope) -> bool) -> bool {
    &&& elsewhere(here, at)
    &&& keep(here)
}

/// Whether every reading of a value as a term has this value in every such
/// scope.
pub open spec fn answers(
    w: World,
    j: formal::Json,
    at: Scope,
    keep: spec_fn(Scope) -> bool,
    v: Value,
) -> bool {
    forall|deep: nat|
        (#[trigger] (readers(deep).term)(j)) matches Some(x) ==> forall|here: Scope| #[trigger]
            kept(here, at, keep) ==> term(w, x, here) == Ok::<Value, Stop>(v)
}

/// What the two worlds and the arguments are to each other.
pub open spec fn held(h: Case) -> bool {
    &&& admits(h.w.module, h.w.env)
    &&& h.row.env == h.w.env
    &&& h.row.module.tokenizers == h.w.module.tokenizers
    &&& h.row.run.now == h.w.run.now
    &&& h.of.len() == h.args.len()
    &&& forall|i: int|
        0 <= i < h.of.len() ==> plainly(#[trigger] h.of[i]) && answers(
            h.w,
            h.of[i],
            h.at,
            h.keep,
            h.args[i],
        )
    // What the arguments read stays as it is where the scope moves to a part of the
    // module, and where an element that a row may bind is added.
    &&& forall|b: Scope, n: nat| (h.keep)(b) ==> #[trigger] (h.keep)(b.part(n))
    &&& forall|a: Scope, b: Scope|
        #![trigger (h.keep)(a), (h.keep)(b)]
        (h.keep)(a) && crate::told::alike(a, b) ==> (h.keep)(b)
    &&& forall|b: Scope, name: Text, i: nat, v: Value|
        (h.keep)(b) && may_bind(name) ==> #[trigger] (h.keep)(b.element(i, name, v))
}

/// A scope of the row alone and one of the draft, inside the elements `bound`:
/// the first names each argument's value, and both have the same under each
/// element the row binds.
pub open spec fn paired(h: Case, a: Scope, b: Scope, bound: Seq<Seq<char>>) -> bool {
    &&& kept(b, h.at, h.keep)
    &&& forall|i: int|
        0 <= i < h.args.len() ==> a.elements.contains_key(#[trigger] reference(i))
            && a.elements[reference(i)] == h.args[i]
    &&& forall|name: Seq<char>| #[trigger]
        bound.contains(name) ==> may_bind(name) && a.elements.contains_key(name)
            && b.elements.contains_key(name) && a.elements[name] == b.elements[name]
}

/// The template filled with the arguments' names.
pub open spec fn named(h: Case, t: formal::Json) -> formal::Json {
    filled_with(t, references(h.args.len()))
}

/// What is shown of a term, `j` being it with the arguments' names: the readers
/// of this depth read it, it stops nothing filled (`y`), and every reading of it
/// has the value of `y`.
pub open spec fn read_at(
    h: Case,
    j: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    y: means::Term,
) -> bool {
    &&& (readers(deep).term)(j) is Some
    &&& term(h.w, y, b) is Ok
    &&& forall|d: nat|
        (#[trigger] (readers(d).term)(j)) matches Some(x) ==> term(h.row, x, a) == term(h.w, y, b)
}

/// The same of a template.
pub open spec fn agrees_at(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    y: means::Term,
) -> bool {
    read_at(h, named(h, t), deep, a, b, y)
}

/// The same of a list of terms, which may splice the arguments.
pub open spec fn listed_at(
    h: Case,
    l: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    ys: Seq<means::Term>,
) -> bool {
    &&& all_of(named(h, l), readers(deep).term) is Some
    &&& each(ys.len(), nth_term(h.w, ys, b)) is Ok
    &&& forall|d: nat|
        all_of(named(h, l), (#[trigger] readers(d)).term) matches Some(xs) ==> xs.len() == ys.len()
            && each(xs.len(), nth_term(h.row, xs, a)) == each(ys.len(), nth_term(h.w, ys, b))
}

/// The same of a predicate.
pub open spec fn holds_at(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    q: means::Predicate,
) -> bool {
    said_read(h, named(h, t), deep, a, b, q)
}

/// The same of a predicate over the JSON itself.
pub open spec fn said_read(
    h: Case,
    j: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    q: means::Predicate,
) -> bool {
    &&& (readers(deep).predicate)(j) is Some
    &&& pred(h.w, q, b) is Ok
    &&& forall|d: nat|
        (#[trigger] (readers(d).predicate)(j)) matches Some(p) ==> pred(h.row, p, a) == pred(
            h.w,
            q,
            b,
        )
}

/// The same of a node by the form of its kind, read by the readers of one depth
/// less.
pub open spec fn formed_at(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    y: means::Term,
) -> bool {
    &&& form::term_form(readers(e), named(h, t)) is Some
    &&& term(h.w, y, b) is Ok
    &&& forall|d: nat|
        (#[trigger] form::term_form(readers(d), named(h, t))) matches Some(x) ==> term(h.row, x, a)
            == term(h.w, y, b)
}

/// The same of a predicate.
pub open spec fn said_at(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    q: means::Predicate,
) -> bool {
    &&& form::predicate_form(readers(e), named(h, t)) is Some
    &&& pred(h.w, q, b) is Ok
    &&& forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), named(h, t))) matches Some(p) ==> pred(
            h.row,
            p,
            a,
        ) == pred(h.w, q, b)
}

/// The names of the arguments are no elements a row binds, so binding one keeps
/// the two scopes paired.
pub proof fn lemma_bind(
    h: Case,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    name: Seq<char>,
    i: nat,
    v: Value,
)
    requires
        held(h),
        paired(h, a, b, bound),
        may_bind(name),
    ensures
        paired(h, a.element(i, name, v), b.element(i, name, v), bound.push(name)),
{
    let a2 = a.element(i, name, v);
    let b2 = b.element(i, name, v);
    assert((h.keep)(b2));
    assert forall|k: int| 0 <= k < h.args.len() implies a2.elements.contains_key(
        #[trigger] reference(k),
    ) && a2.elements[reference(k)] == h.args[k] by {
        assert(reference(k)[0] == '\0');
        assert(reference(k) != name);
    }
    assert forall|n: Seq<char>| #[trigger] bound.push(name).contains(n) implies may_bind(n)
        && a2.elements.contains_key(n) && b2.elements.contains_key(n) && a2.elements[n]
        == b2.elements[n] by {
        if n != name {
            let k = choose|k: int| 0 <= k < bound.push(name).len() && bound.push(name)[k] == n;
            assert(bound[k] == n);
            assert(bound.contains(n));
        }
    }
}

/// Moving to a part of the module changes only where a scope is.
pub proof fn lemma_moved(h: Case, a: Scope, b: Scope, bound: Seq<Seq<char>>, n: nat, m: nat)
    requires
        held(h),
        paired(h, a, b, bound),
    ensures
        paired(h, a.part(n), b.part(m), bound),
{
    assert((h.keep)(b));
    assert((h.keep)(b.part(m)));
}

/// A hole for one argument.
proof fn lemma_hole(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        paired(h, a, b, bound),
        hole_of(t) matches Some(Hole::Term(_)),
        (readers(deep).term)(filled_with(t, h.of)) == Some(y),
    ensures
        agrees_at(h, t, deep, a, b, y),
{
    let m = match hole_of(t) {
        Some(Hole::Term(m)) => m as int,
        _ => 0,
    };
    lemma_readers(deep, filled_with(t, h.of));
    if m < h.of.len() {
        assert(filled_with(t, h.of) == h.of[m]);
        assert(named(h, t) == referred(m));
        assert(answers(h.w, h.of[m], h.at, h.keep, h.args[m]));
        assert(term(h.w, y, b) == Ok::<Value, Stop>(h.args[m]));
        lemma_readers(deep, referred(m));
        lemma_referred(readers((deep - 1) as nat), m);
        assert forall|d: nat| (#[trigger] (readers(d).term)(named(h, t))) is Some implies {
            let x = (((readers(d).term)(named(h, t))))->0;
            term(h.row, x, a) == term(h.w, y, b)
        } by {
            lemma_readers(d, referred(m));
            if d > 0 {
                lemma_referred(readers((d - 1) as nat), m);
                assert(reference(m).len() > 0);
                lemma_element_value(h.row, reference(m), a);
            }
        }
    } else {
        assert(filled_with(t, h.of) == formal::Json::Null);
        lemma_null_unread(readers((deep - 1) as nat));
    }
}

/// An element is what the scope has under its name.
proof fn lemma_element_value(w: World, name: Text, at: Scope)
    requires
        at.elements.contains_key(name),
    ensures
        term(w, means::Term::Element(name), at) == Ok::<Value, Stop>(at.elements[name]),
{
    reveal(term);
}

/// `null` is no term.
proof fn lemma_null_unread(r: form::Readers)
    ensures
        form::term_form(r, formal::Json::Null) is None,
{
    reveal(form::term_form);
    reveal(form::only);
    reveal(form::exactly);
}

/// A tidy term filled with the arguments, read by the readers of some depth.
pub proof fn lemma_term_filled(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        tidy_at(t, Spot::Term, bound),
        paired(h, a, b, bound),
        (readers(deep).term)(filled_with(t, h.of)) == Some(y),
    ensures
        agrees_at(h, t, deep, a, b, y),
    decreases parts(t), 3nat,
{
    if hole_of(t) is Some {
        lemma_hole(h, t, deep, a, b, bound, y);
    } else {
        lemma_readers(deep, filled_with(t, h.of));
        let e = (deep - 1) as nat;
        let shape = term_shape(t)->0;
        assert(node_is(t, shape, bound));
        match shape {
            Shape::Constant | Shape::Time | Shape::Element => {
                lemma_leaf_term(h, t, shape, e, a, b, bound, y);
            },
            Shape::Call => lemma_call_term(h, t, e, a, b, bound, y),
            Shape::Choose => lemma_choose_term(h, t, e, a, b, bound, y),
            Shape::AsValue => lemma_bool_term(h, t, e, a, b, bound, y),
            _ => {
                assert(shape is Asks);
                lemma_box_term(h, t, e, a, b, bound, y);
            },
        }
        lemma_readers(deep, named(h, t));
        assert forall|d: nat| (#[trigger] (readers(d).term)(named(h, t))) is Some implies {
            let x = (((readers(d).term)(named(h, t))))->0;
            term(h.row, x, a) == term(h.w, y, b)
        } by {
            lemma_readers(d, named(h, t));
        }
    }
}

/// A tidy predicate filled with the arguments, in the same way.
pub proof fn lemma_pred_filled(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        tidy_at(t, Spot::Pred, bound),
        paired(h, a, b, bound),
        (readers(deep).predicate)(filled_with(t, h.of)) == Some(q),
    ensures
        holds_at(h, t, deep, a, b, q),
    decreases parts(t), 3nat,
{
    assert(hole_of(t) is None);
    lemma_readers(deep, filled_with(t, h.of));
    let e = (deep - 1) as nat;
    let shape = pred_shape(t)->0;
    assert(node_is(t, shape, bound));
    match shape {
        Shape::All | Shape::Any => lemma_connective(h, t, shape, e, a, b, bound, q),
        Shape::Not | Shape::Settle => lemma_of_one(h, t, shape, e, a, b, bound, q),
        Shape::Literal => lemma_literal_pred(h, t, e, a, b, bound, q),
        Shape::Present | Shape::Truth => lemma_of_term(h, t, shape, e, a, b, bound, q),
        Shape::Some | Shape::Every => lemma_quantified_pred(h, t, shape, e, a, b, bound, q),
        _ => {
            assert(shape is Test);
            lemma_test_pred(h, t, e, a, b, bound, q);
        },
    }
    lemma_readers(deep, named(h, t));
    assert forall|d: nat| (#[trigger] (readers(d).predicate)(named(h, t))) is Some implies {
        let p = (((readers(d).predicate)(named(h, t))))->0;
        pred(h.row, p, a) == pred(h.w, q, b)
    } by {
        lemma_readers(d, named(h, t));
    }
}

/// The items of a list of terms, each read as one term.
pub proof fn lemma_terms_filled(
    h: Case,
    l: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    ys: Seq<means::Term>,
)
    requires
        held(h),
        tidy_at(l, Spot::Terms, bound),
        paired(h, a, b, bound),
        all_of(filled_with(l, h.of), readers(deep).term) == Some(ys),
    ensures
        listed_at(h, l, deep, a, b, ys),
    decreases parts(l), 2nat,
{
    let refs = references(h.args.len());
    lemma_items(l, bound, h.of);
    lemma_items(l, bound, refs);
    let from = sources(l->List_0, l->List_0.len(), h.of.len());
    let filled = filled_items(l, l->List_0.len(), h.of);
    let asked = filled_items(l, l->List_0.len(), refs);
    assert(filled_with(l, h.of)->List_0 == filled);
    assert(named(h, l)->List_0 == asked);
    assert(ys.len() == from.len());
    assert forall|k: int| #![trigger asked[k]] 0 <= k < ys.len() implies read_at(
        h,
        asked[k],
        deep,
        a.part(k as nat),
        b.part(k as nat),
        ys[k],
    ) by {
        assert((readers(deep).term)(filled[k]) == Some(ys[k]));
        lemma_moved(h, a, b, bound, k as nat, k as nat);
        match from[k] {
            Source::Arg(m) => {
                assert(filled[k] == h.of[m]);
                assert(asked[k] == referred(m));
                lemma_argument(h, m, deep, a.part(k as nat), b.part(k as nat), bound, ys[k]);
            },
            Source::Item(i) => {
                let item = l->List_0[i];
                assert(filled[k] == filled_with(item, h.of));
                assert(asked[k] == named(h, item));
                lemma_term_filled(h, item, deep, a.part(k as nat), b.part(k as nat), bound, ys[k]);
            },
        }
    }
    assert(all_of(named(h, l), readers(deep).term) is Some) by {
        assert forall|k: int| 0 <= k < asked.len() implies (readers(deep).term)(
            #[trigger] asked[k],
        ) is Some by {}
    }
    let right = nth_term(h.w, ys, b);
    assert forall|k: int| 0 <= k < ys.len() implies (#[trigger] right(k)) is Ok by {
        assert(read_at(h, asked[k], deep, a.part(k as nat), b.part(k as nat), ys[k]));
    }
    lemma_each(ys.len(), right);
    assert forall|d: nat| all_of(named(h, l), (#[trigger] readers(d)).term) is Some implies {
        let xs = (all_of(named(h, l), (readers(d)).term))->0;
        xs.len() == ys.len() && each(xs.len(), nth_term(h.row, xs, a)) == each(ys.len(), right)
    } by {
        if let Some(xs) = all_of(named(h, l), readers(d).term) {
            assert(xs.len() == ys.len());
            let left = nth_term(h.row, xs, a);
            assert forall|k: int| 0 <= k < ys.len() implies #[trigger] left(k) == right(k) by {
                assert(read_at(h, asked[k], deep, a.part(k as nat), b.part(k as nat), ys[k]));
                assert((readers(d).term)(asked[k]) == Some(xs[k]));
            }
            each_same(ys.len(), left, right);
        }
    }
}

/// An argument where the row asks for it.
proof fn lemma_argument(
    h: Case,
    m: int,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        paired(h, a, b, bound),
        0 <= m < h.of.len(),
        (readers(deep).term)(h.of[m]) == Some(y),
    ensures
        read_at(h, referred(m), deep, a, b, y),
{
    lemma_readers(deep, h.of[m]);
    lemma_readers(deep, referred(m));
    assert(answers(h.w, h.of[m], h.at, h.keep, h.args[m]));
    assert(term(h.w, y, b) == Ok::<Value, Stop>(h.args[m]));
    lemma_referred(readers((deep - 1) as nat), m);
    assert forall|d: nat| (#[trigger] (readers(d).term)(referred(m))) is Some implies {
        let x = (((readers(d).term)(referred(m))))->0;
        term(h.row, x, a) == term(h.w, y, b)
    } by {
        lemma_readers(d, referred(m));
        if d > 0 {
            lemma_referred(readers((d - 1) as nat), m);
            assert(reference(m).len() > 0);
            lemma_element_value(h.row, reference(m), a);
        }
    }
}

/// A node with no term in it is filled with nothing.
proof fn lemma_leaf(t: formal::Json, shape: Shape, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        node_is(t, shape, bound),
        shape is Constant || shape is Time || shape is Element || shape is Literal,
    ensures
        filled_with(t, of) == t,
{
    assert forall|i: int| 0 <= i < t->Object_0.len() implies count(#[trigger] part(t, i)) == 0 by {
        let member = t->Object_0[i];
        assert(tidy_at(member.1, spot_of(shape, member.0), inside(t, shape, member.0, bound)));
    }
    lemma_no_holes(t, t->Object_0.len());
    lemma_clean(t, of);
}

/// What holds no hole in any part has none.
proof fn lemma_no_holes(t: formal::Json, n: nat)
    requires
        hole_of(t) is None,
        n <= breadth(t),
        forall|i: int| 0 <= i < n ==> count(#[trigger] part(t, i)) == 0,
    ensures
        count_to(t, n) == 0,
        n == breadth(t) ==> count(t) == 0,
    decreases n,
{
    reveal_with_fuel(count_to, 2);
    reveal_with_fuel(count, 1);
    if n > 0 {
        lemma_no_holes(t, (n - 1) as nat);
        assert(count(part(t, n - 1)) == 0);
    }
}

/// `const`, the run's time and an element.
#[verifier::spinoff_prover]
proof fn lemma_leaf_term(
    h: Case,
    t: formal::Json,
    shape: Shape,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, shape, bound),
        term_shape(t) == Some(shape),
        shape is Constant || shape is Time || shape is Element,
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
{
    let refs = references(h.args.len());
    lemma_leaf(t, shape, bound, h.of);
    lemma_leaf(t, shape, bound, refs);
    reveal(form::term_form);
    reveal(term);
    letters!["now" "start" "end"];
    assert(form::term_form(readers(e), t) == Some(y));
    assert forall|d: nat| (#[trigger] form::term_form(readers(d), named(h, t))) is Some implies {
        let x = ((form::term_form(readers(d), named(h, t))))->0;
        term(h.row, x, a) == term(h.w, y, b)
    } by {
        if let Some(x) = form::term_form(readers(d), t) {
            assert(x == y);
        }
    }
    if shape is Element {
        let name = get(t, "element"@)->0->Str_0;
        assert(bound.contains(name));
        assert(y == means::Term::Element(name));
    }
}

/// `bool`, a predicate's value.
#[verifier::spinoff_prover]
proof fn lemma_bool_term(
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
        node_is(t, Shape::AsValue, bound),
        term_shape(t) == Some(Shape::AsValue),
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    lemma_node(t, Shape::AsValue, bound, h.of);
    lemma_node(t, Shape::AsValue, bound, refs);
    letters!["bool" "do" "where" "args" "origin"];
    reveal(form::term_form);
    let child = get(t, "bool"@)->0;
    lemma_part(t, Shape::AsValue, bound, "bool"@);
    let q = (readers(e).predicate)(filled_with(child, h.of))->0;
    assert(y == means::Term::Bool(Box::new(q)));
    lemma_pred_filled(h, child, e, a, b, bound, q);
    reveal(term);
    assert(form::term_form(readers(e), named(h, t)) is Some);
    assert forall|d: nat| (#[trigger] form::term_form(readers(d), named(h, t))) is Some implies {
        let x = ((form::term_form(readers(d), named(h, t))))->0;
        term(h.row, x, a) == term(h.w, y, b)
    } by {
        if let Some(x) = form::term_form(readers(d), named(h, t)) {
            let p = (readers(d).predicate)(named(h, child))->0;
            assert(x == means::Term::Bool(Box::new(p)));
        }
    }
}

/// Cases that say the same one by one have the same first true one.
proof fn lemma_first_case(
    u: World,
    left: Seq<(means::Predicate, means::Term)>,
    a: Scope,
    w: World,
    right: Seq<(means::Predicate, means::Term)>,
    b: Scope,
    i: nat,
)
    requires
        left.len() == right.len(),
        forall|k: int|
            #![trigger left[k]]
            0 <= k < left.len() ==> {
                &&& pred(u, left[k].0, a.part(k as nat)) == pred(w, right[k].0, b.part(k as nat))
                &&& pred(w, right[k].0, b.part(k as nat)) is Ok
                &&& term(u, left[k].1, a.part(k as nat)) == term(w, right[k].1, b.part(k as nat))
                &&& term(w, right[k].1, b.part(k as nat)) is Ok
            },
    ensures
        first_case(u, left, a, i) == first_case(w, right, b, i),
        first_case(w, right, b, i) is Ok,
    decreases right.len() - i,
{
    lemma_case(u, left, a, i);
    lemma_case(w, right, b, i);
    if i < right.len() {
        assert(left[i as int] == left[i as int]);
        lemma_first_case(u, left, a, w, right, b, i + 1);
    }
}

/// What is shown of the cases of a `choose`, `cases` read from them filled.
pub open spec fn cases_at(
    h: Case,
    l: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    cases: Seq<(means::Predicate, means::Term)>,
) -> bool {
    &&& form::cases(readers(deep), named(h, l)) is Some
    &&& forall|k: int|
        #![trigger cases[k]]
        0 <= k < cases.len() ==> pred(h.w, cases[k].0, b.part(k as nat)) is Ok && term(
            h.w,
            cases[k].1,
            b.part(k as nat),
        ) is Ok
    &&& forall|d: nat|
        (#[trigger] form::cases(readers(d), named(h, l))) matches Some(xs) ==> same_cases(
            h,
            xs,
            a,
            cases,
            b,
        )
}

/// Whether cases of the row alone say what cases of the draft say, one by one.
pub open spec fn same_cases(
    h: Case,
    xs: Seq<(means::Predicate, means::Term)>,
    a: Scope,
    cases: Seq<(means::Predicate, means::Term)>,
    b: Scope,
) -> bool {
    &&& xs.len() == cases.len()
    &&& forall|k: int|
        #![trigger xs[k]]
        0 <= k < xs.len() ==> pred(h.row, xs[k].0, a.part(k as nat)) == pred(
            h.w,
            cases[k].0,
            b.part(k as nat),
        ) && term(h.row, xs[k].1, a.part(k as nat)) == term(h.w, cases[k].1, b.part(k as nat))
}

/// The cases of a `choose`, each a predicate and a term.
#[verifier::spinoff_prover]
proof fn lemma_cases_filled(
    h: Case,
    l: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    cases: Seq<(means::Predicate, means::Term)>,
)
    requires
        held(h),
        paired(h, a, b, bound),
        tidy_at(l, Spot::Cases, bound),
        form::cases(readers(e), filled_with(l, h.of)) == Some(cases),
    ensures
        cases_at(h, l, e, a, b, cases),
    decreases parts(l), 2nat,
{
    let refs = references(h.args.len());
    lemma_case_items(l, bound, h.of);
    lemma_case_items(l, bound, refs);
    let items = l->List_0;
    let filled = filled_with(l, h.of)->List_0;
    let asked = named(h, l)->List_0;
    assert(cases.len() == items.len());
    assert forall|k: int| #![trigger asked[k]] 0 <= k < items.len() implies pair_at(
        h,
        asked[k],
        e,
        a.part(k as nat),
        b.part(k as nat),
        cases[k],
    ) by {
        let item = items[k];
        let p = item->List_0[0];
        let x = item->List_0[1];
        assert(filled[k] == formal::Json::List(seq![filled_with(p, h.of), filled_with(x, h.of)]));
        assert(asked[k] == formal::Json::List(seq![named(h, p), named(h, x)]));
        assert(form::two(filled[k], readers(e).predicate, readers(e).term) == Some(cases[k]));
        lemma_moved(h, a, b, bound, k as nat, k as nat);
        lemma_pred_filled(h, p, e, a.part(k as nat), b.part(k as nat), bound, cases[k].0);
        lemma_term_filled(h, x, e, a.part(k as nat), b.part(k as nat), bound, cases[k].1);
    }
    assert(form::cases(readers(e), named(h, l)) is Some) by {
        assert forall|k: int| 0 <= k < asked.len() implies form::two(
            #[trigger] asked[k],
            readers(e).predicate,
            readers(e).term,
        ) is Some by {
            assert(pair_at(h, asked[k], e, a.part(k as nat), b.part(k as nat), cases[k]));
        }
    }
    assert forall|k: int| #![trigger cases[k]] 0 <= k < cases.len() implies pred(
        h.w,
        cases[k].0,
        b.part(k as nat),
    ) is Ok && term(h.w, cases[k].1, b.part(k as nat)) is Ok by {
        assert(pair_at(h, asked[k], e, a.part(k as nat), b.part(k as nat), cases[k]));
    }
    assert forall|d: nat|
        (#[trigger] form::cases(readers(d), named(h, l))) is Some implies same_cases(
        h,
        form::cases(readers(d), named(h, l))->0,
        a,
        cases,
        b,
    ) by {
        let xs = form::cases(readers(d), named(h, l))->0;
        assert(xs.len() == asked.len());
        assert forall|k: int| #![trigger xs[k]] 0 <= k < xs.len() implies pred(
            h.row,
            xs[k].0,
            a.part(k as nat),
        ) == pred(h.w, cases[k].0, b.part(k as nat)) && term(h.row, xs[k].1, a.part(k as nat))
            == term(h.w, cases[k].1, b.part(k as nat)) by {
            assert(pair_at(h, asked[k], e, a.part(k as nat), b.part(k as nat), cases[k]));
            assert(form::two(asked[k], readers(d).predicate, readers(d).term) == Some(xs[k]));
        }
    }
}

/// What is shown of one case, `j` being it with the arguments' names.
pub open spec fn pair_at(
    h: Case,
    j: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    case: (means::Predicate, means::Term),
) -> bool {
    &&& j is List
    &&& j->List_0.len() == 2
    &&& said_read(h, j->List_0[0], deep, a, b, case.0)
    &&& read_at(h, j->List_0[1], deep, a, b, case.1)
}

/// `choose`.
#[verifier::spinoff_prover]
proof fn lemma_choose_term(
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
        node_is(t, Shape::Choose, bound),
        term_shape(t) == Some(Shape::Choose),
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Choose, bound, h.of);
    lemma_node(t, Shape::Choose, bound, refs);
    letters!["choose" "else" "do" "where" "args" "origin"];
    reveal(form::term_form);
    let list = get(t, "choose"@)->0;
    lemma_part(t, Shape::Choose, bound, "choose"@);
    assert(y is Choose);
    let cases = y->Choose_0;
    let otherwise = y->Choose_1;
    assert(form::cases(readers(e), filled_with(list, h.of)) == Some(cases));
    lemma_cases_filled(h, list, e, a, b, bound, cases);
    // The `else`, where there is one.
    let other = get(t, "else"@);
    let n = cases.len();
    if other is Some {
        lemma_part(t, Shape::Choose, bound, "else"@);
        lemma_moved(h, a, b, bound, n, n);
        lemma_term_filled(h, other->0, e, a.part(n), b.part(n), bound, *otherwise->0);
    }
    assert(form::term_form(readers(e), fx) is Some);
    reveal(term);
    assert forall|k: int| #![trigger cases[k]] 0 <= k < cases.len() implies pred(
        h.w,
        cases[k].0,
        b.part(k as nat),
    ) == pred(h.w, cases[k].0, b.part(k as nat)) by {}
    lemma_first_case(h.w, cases, b, h.w, cases, b, 0);
    assert(term(h.w, y, b) is Ok);
    assert forall|d: nat| (#[trigger] form::term_form(readers(d), fx)) is Some implies term(
        h.row,
        form::term_form(readers(d), fx)->0,
        a,
    ) == term(h.w, y, b) by {
        let x = form::term_form(readers(d), fx)->0;
        assert(x is Choose);
        let left = x->Choose_0;
        assert(form::cases(readers(d), named(h, list)) == Some(left));
        assert(same_cases(h, left, a, cases, b));
        assert forall|k: int| #![trigger left[k]] 0 <= k < left.len() implies {
            &&& pred(h.row, left[k].0, a.part(k as nat)) == pred(h.w, cases[k].0, b.part(k as nat))
            &&& pred(h.w, cases[k].0, b.part(k as nat)) is Ok
            &&& term(h.row, left[k].1, a.part(k as nat)) == term(h.w, cases[k].1, b.part(k as nat))
            &&& term(h.w, cases[k].1, b.part(k as nat)) is Ok
        } by {
            assert(cases[k] == cases[k]);
        }
        lemma_first_case(h.row, left, a, h.w, cases, b, 0);
    }
}

} // verus!
