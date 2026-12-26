//! The induction over a tidy template: the row filled with any arguments is read
//! wherever it is read filled with their names, and has the same value.

use opentide_semantics::canonical::{get, needs_case};
use opentide_semantics::env::{Ask, Env, Fate, Scope, Stop, each, taken};
use opentide_semantics::form::{self, all_of, only, readers};
use opentide_semantics::formed::{admits, must_agree};
use opentide_semantics::function::call;
use opentide_semantics::json as formal;
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{World, arguments, first_case, over_elements, pred, reply, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{
    inner_of, lemma_arguments, lemma_call, lemma_case, lemma_pred, nth_argument, nth_pred,
    nth_term,
};
use opentide_semantics::equation::saying;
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
    /// The elements that the arguments read, by name.
    pub keep: Set<Text>,
    /// The values of the arguments.
    pub args: Seq<Value>,
}

/// Whether a scope differs from the one of the arguments in elements that none
/// of them reads.
pub open spec fn kept(here: Scope, at: Scope, keep: Set<Text>) -> bool {
    &&& elsewhere(here, at)
    &&& forall|name: Text| #[trigger]
        keep.contains(name) ==> here.elements.contains_key(name) && at.elements.contains_key(name)
            && here.elements[name] == at.elements[name]
}

/// Whether every reading of a value as a term has this value in every such
/// scope.
pub open spec fn answers(
    w: World,
    j: formal::Json,
    at: Scope,
    keep: Set<Text>,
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
    &&& forall|name: Text| #[trigger] h.keep.contains(name) ==> name == "it"@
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
pub open spec fn read_at(h: Case, j: formal::Json, deep: nat, a: Scope, b: Scope, y: means::Term) -> bool {
    &&& (readers(deep).term)(j) is Some
    &&& term(h.w, y, b) is Ok
    &&& forall|d: nat|
        (#[trigger] (readers(d).term)(j)) matches Some(x) ==> term(h.row, x, a) == term(h.w, y, b)
}

/// The same of a template.
pub open spec fn agrees_at(h: Case, t: formal::Json, deep: nat, a: Scope, b: Scope, y: means::Term) -> bool {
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
        (#[trigger] (readers(d).predicate)(j)) matches Some(p) ==> pred(h.row, p, a) == pred(h.w, q, b)
}

/// The same of a node by the form of its kind, read by the readers of one depth
/// less.
pub open spec fn formed_at(h: Case, t: formal::Json, e: nat, a: Scope, b: Scope, y: means::Term) -> bool {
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
    reveal_strlit("it");
    let a2 = a.element(i, name, v);
    let b2 = b.element(i, name, v);
    assert(name != "it"@);
    assert forall|n: Text| #[trigger] h.keep.contains(n) implies b2.elements.contains_key(n)
        && h.at.elements.contains_key(n) && b2.elements[n] == h.at.elements[n] by {
        assert(n != name);
    }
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
        paired(h, a, b, bound),
    ensures
        paired(h, a.part(n), b.part(m), bound),
{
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
        assert forall|d: nat|
            (#[trigger] (readers(d).term)(named(h, t))) is Some implies {
            let x = (((readers(d).term)(named(h, t))))->0;
            term(h.row, x, a)
            == term(h.w, y, b)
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
        assert forall|d: nat|
            (#[trigger] (readers(d).term)(named(h, t))) is Some implies {
            let x = (((readers(d).term)(named(h, t))))->0;
            term(h.row, x, a)
            == term(h.w, y, b)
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
    assert forall|d: nat|
        (#[trigger] (readers(d).predicate)(named(h, t))) is Some implies {
            let p = (((readers(d).predicate)(named(h, t))))->0;
            pred(h.row, p, a)
        == pred(h.w, q, b)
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
    assert forall|d: nat|
        all_of(named(h, l), (#[trigger] readers(d)).term) is Some implies {
            let xs = (all_of(named(h, l), (readers(d)).term))->0;
            xs.len()
        == ys.len() && each(xs.len(), nth_term(h.row, xs, a)) == each(ys.len(), right)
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
    assert forall|d: nat|
        (#[trigger] (readers(d).term)(referred(m))) is Some implies {
            let x = (((readers(d).term)(referred(m))))->0;
            term(h.row, x, a)
        == term(h.w, y, b)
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
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), named(h, t))) is Some implies {
            let x = ((form::term_form(readers(d), named(h, t))))->0;
            term(
        h.row,
        x,
        a,
    ) == term(h.w, y, b)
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
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), named(h, t))) is Some implies {
            let x = ((form::term_form(readers(d), named(h, t))))->0;
            term(
        h.row,
        x,
        a,
    ) == term(h.w, y, b)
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
    assert forall|k: int|
        #![trigger cases[k]]
        0 <= k < cases.len() implies pred(h.w, cases[k].0, b.part(k as nat)) == pred(
        h.w,
        cases[k].0,
        b.part(k as nat),
    ) by {}
    lemma_first_case(h.w, cases, b, h.w, cases, b, 0);
    assert(term(h.w, y, b) is Ok);
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), fx)) is Some implies term(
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

/// A box that reads its arguments alone: it is asked about their values, and
/// the environment's answer does not depend on where.
#[verifier::spinoff_prover]
proof fn lemma_box_term(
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
        node_is(t, Shape::Asks, bound),
        term_shape(t) == Some(Shape::Asks),
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Asks, bound, h.of);
    lemma_node(t, Shape::Asks, bound, refs);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds"];
    reveal(form::term_form);
    reveal(form::opaque);
    assert(y is Opaque);
    let ask = y->Opaque_0;
    lemma_signature(t, e, h.of, ask);
    let written = get(t, "args"@);
    let ys = if written is Some {
        all_of(filled_with(written->0, h.of), readers(e).term)->0
    } else {
        Seq::empty()
    };
    if written is Some {
        lemma_part(t, Shape::Asks, bound, "args"@);
        let list = written->0;
        lemma_box_arguments(h, list, bound, h.of, readers(e));
        lemma_terms_filled(h, list, e, a, b, bound, ys);
        lemma_box_arguments(h, list, bound, refs, readers(e));
    }
    assert(ask.args == as_arguments(ys));
    assert(form::term_form(readers(e), fx) is Some) by {
        lemma_same_signature(t, e, e, h.of, refs, ask);
    }
    lemma_asked_values(h.w, ys, b);
    lemma_box_stops_nothing(h.w, ask, ys, b);
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), fx)) is Some implies {
            let x = ((form::term_form(readers(d), fx)))->0;
            term(h.row, x, a)
        == term(h.w, y, b) && term(h.w, y, b) is Ok
        } by {
        if let Some(x) = form::term_form(readers(d), fx) {
            assert(x is Opaque);
            let asked = x->Opaque_0;
            lemma_signature(t, d, refs, asked);
            let xs = if written is Some {
                all_of(filled_with(written->0, refs), readers(d).term)->0
            } else {
                Seq::empty()
            };
            if written is Some {
                lemma_part(t, Shape::Asks, bound, "args"@);
                lemma_box_arguments(h, written->0, bound, refs, readers(d));
            }
            assert(asked.args == as_arguments(xs));
            lemma_asked_values(h.row, xs, a);
            assert(asked.name == ask.name);
            lemma_same_answer(h, asked, ask, xs, ys, a, b);
        }
    }
}

/// Terms as the arguments of a box that names none.
pub open spec fn as_arguments(of: Seq<means::Term>) -> Seq<means::Argument> {
    of.map_values(|x: means::Term| means::Argument::Term(None, x))
}

/// What a box of a tidy template says of itself, however it is filled.
pub open spec fn signed(t: formal::Json, of: means::Opaque) -> bool {
    &&& get(t, "box"@) == Some(formal::Json::Str(of.name))
    &&& of.reads is Args
    &&& of.repeats is Always
    &&& of.on_failure == Some(OnFailure::Missing)
    &&& of.holds is None
}

/// The signature of a box that is read from a filled one.
#[verifier::spinoff_prover]
proof fn lemma_signature(t: formal::Json, e: nat, of: Seq<formal::Json>, ask: means::Opaque)
    requires
        node_is(t, Shape::Asks, Seq::empty()) || exists|bound: Seq<Seq<char>>|
            node_is(t, Shape::Asks, bound),
        form::opaque(readers(e), filled_with(t, of)) == Some(ask),
    ensures
        signed(t, ask),
        match get(t, "args"@) {
            Some(list) => form::arguments(readers(e), filled_with(list, of)) == Some(ask.args),
            None => ask.args == Seq::<means::Argument>::empty(),
        },
{
    let bound = if node_is(t, Shape::Asks, Seq::empty()) {
        Seq::empty()
    } else {
        choose|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound)
    };
    lemma_node(t, Shape::Asks, bound, of);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds" "group" "table"
        "outside" "always" "never" "missing" "drop" "fail" "run"];
    reveal(form::opaque);
    assert forall|a: Depends, b: Depends| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert forall|a: Repeats, b: Repeats| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert forall|a: OnFailure, b: OnFailure| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert(Depends::Args.word() == formal::value_of(formal::Json::Str("args"@)));
    assert(Repeats::Always.word() == formal::value_of(formal::Json::Str("always"@)));
    assert(OnFailure::Missing.word() == formal::value_of(formal::Json::Str("missing"@)));
}

/// A box filled with the names is read where the one filled with the arguments
/// is, if its arguments are.
#[verifier::spinoff_prover]
proof fn lemma_same_signature(
    t: formal::Json,
    e: nat,
    d: nat,
    of: Seq<formal::Json>,
    refs: Seq<formal::Json>,
    ask: means::Opaque,
)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound),
        form::term_form(readers(e), filled_with(t, of)) == Some(means::Term::Opaque(ask)),
        term_shape(t) == Some(Shape::Asks),
        get(t, "args"@) matches Some(list) ==> form::arguments(
            readers(d),
            filled_with(list, refs),
        ) is Some,
    ensures
        form::term_form(readers(d), filled_with(t, refs)) is Some,
{
    let bound = choose|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound);
    lemma_node(t, Shape::Asks, bound, of);
    lemma_node(t, Shape::Asks, bound, refs);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds"];
    reveal(form::term_form);
    reveal(form::opaque);
}

/// A box's arguments filled are read as its items are, none of them named.
#[verifier::spinoff_prover]
proof fn lemma_box_arguments(
    h: Case,
    l: formal::Json,
    bound: Seq<Seq<char>>,
    of: Seq<formal::Json>,
    r: form::Readers,
)
    requires
        held(h),
        tidy_at(l, Spot::Terms, bound),
        of == h.of || of == references(h.args.len()),
    ensures
        form::arguments(r, filled_with(l, of)) == match all_of(filled_with(l, of), r.term) {
            Some(xs) => Some(as_arguments(xs)),
            None => None,
        },
{
    assert forall|i: int| 0 <= i < of.len() implies plainly(#[trigger] of[i]) by {
        if of == h.of {
            assert(plainly(h.of[i]));
        } else {
            lemma_reference_plainly(i);
        }
    }
    lemma_items(l, bound, of);
    let from = sources(l->List_0, l->List_0.len(), of.len());
    let made = filled_items(l, l->List_0.len(), of);
    assert forall|k: int| 0 <= k < made.len() implies unnamed(#[trigger] made[k]) by {
        match from[k] {
            Source::Arg(m) => {
                assert(plainly(of[m]));
                lemma_plain_unnamed(of[m]);
            },
            Source::Item(i) => {
                lemma_tidy_unnamed(l->List_0[i], bound, of);
            },
        }
    }
    let read = |j: formal::Json| form::argument(r, j);
    assert forall|k: int| 0 <= k < made.len() implies #[trigger] read(made[k]) == match (r.term)(
        made[k],
    ) {
        Some(x) => Some(means::Argument::Term(None, x)),
        None => None,
    } by {
        assert(unnamed(made[k]));
    }
    assert(form::arguments(r, filled_with(l, of)) == all_of(filled_with(l, of), read));
    if all_of(filled_with(l, of), r.term) is Some {
        assert forall|k: int| 0 <= k < made.len() implies read(#[trigger] made[k]) is Some by {
            assert((r.term)(made[k]) is Some);
        }
        assert(all_of(filled_with(l, of), read)->0 =~= as_arguments(
            all_of(filled_with(l, of), r.term)->0,
        ));
    } else {
        let k = choose|k: int| 0 <= k < made.len() && !((r.term)(#[trigger] made[k]) is Some);
        assert(read(made[k]) is None);
    }
}

/// A reference has the shape of a term.
proof fn lemma_reference_plainly(i: int)
    ensures
        plainly(referred(i)),
{
    letters!["row" "element"];
    assert("row"@ != "element"@);
    lemma_one("element"@, formal::Json::Str(reference(i)));
    assert(referred(i) == one("element"@, formal::Json::Str(reference(i))));
}

/// The values of a box's arguments are those of its terms.
proof fn lemma_asked_values(w: World, of: Seq<means::Term>, at: Scope)
    ensures
        arguments(w, as_arguments(of), at) == each(of.len(), nth_term(w, of, at)),
{
    lemma_arguments(w, as_arguments(of), at);
    let left = nth_argument(w, as_arguments(of), at);
    let right = nth_term(w, of, at);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] left(i) == right(i) by {
        assert(as_arguments(of)[i] == means::Argument::Term(None, of[i]));
    }
    each_same(of.len(), left, right);
}

/// A box that gives `missing` where it fails stops nothing.
proof fn lemma_box_stops_nothing(w: World, ask: means::Opaque, of: Seq<means::Term>, at: Scope)
    requires
        ask.on_failure == Some(OnFailure::Missing),
        ask.args == as_arguments(of),
        each(of.len(), nth_term(w, of, at)) is Ok,
    ensures
        term(w, means::Term::Opaque(ask), at) is Ok,
{
    lemma_asked_values(w, of, at);
    reveal(term);
    reveal(reply);
}

/// Two boxes of one signature asked about the same values are answered alike.
#[verifier::spinoff_prover]
proof fn lemma_same_answer(
    h: Case,
    left: means::Opaque,
    right: means::Opaque,
    xs: Seq<means::Term>,
    ys: Seq<means::Term>,
    a: Scope,
    b: Scope,
)
    requires
        held(h),
        left.name == right.name,
        left.reads is Args,
        right.reads is Args,
        left.repeats is Always,
        right.repeats is Always,
        left.on_failure == Some(OnFailure::Missing),
        right.on_failure == Some(OnFailure::Missing),
        left.holds is None,
        right.holds is None,
        left.args == as_arguments(xs),
        right.args == as_arguments(ys),
        each(xs.len(), nth_term(h.row, xs, a)) == each(ys.len(), nth_term(h.w, ys, b)),
    ensures
        term(h.row, means::Term::Opaque(left), a) == term(h.w, means::Term::Opaque(right), b),
{
    lemma_asked_values(h.row, xs, a);
    lemma_asked_values(h.w, ys, b);
    reveal(term);
    reveal(reply);
    if let Ok(values) = each(ys.len(), nth_term(h.w, ys, b)) {
        let one = Ask { call: left, args: values, inputs: Seq::empty(), site: a.site };
        let other = Ask { call: right, args: values, inputs: Seq::empty(), site: b.site };
        assert(must_agree(one, other));
        assert((h.w.env.boxes)(one) == (h.w.env.boxes)(other));
    }
}

/// `all` and `any`.
#[verifier::spinoff_prover]
proof fn lemma_connective(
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
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
            let p = ((form::predicate_form(readers(d), fx)))->0;
            pred(h.row, p, a)
        == pred(h.w, q, b)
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
proof fn lemma_of_one(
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
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
            let p = ((form::predicate_form(readers(d), fx)))->0;
            pred(h.row, p, a)
        == pred(h.w, q, b)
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
proof fn lemma_literal_pred(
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
            pred(
        h.row,
        p,
        a,
    ) == pred(h.w, q, b)
        } by {
        if let Some(p) = form::predicate_form(readers(d), t) {
            assert(p == q);
            lemma_pred(h.row, p, a);
        }
    }
}

/// `present` and `truth`, a predicate of a term.
#[verifier::spinoff_prover]
proof fn lemma_of_term(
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
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
            let p = ((form::predicate_form(readers(d), fx)))->0;
            pred(h.row, p, a)
        == pred(h.w, q, b)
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
        forall|i: nat, x: Value|
            (#[trigger] pred(w, q, b.part(1).element(i, name, x))) is Ok,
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
        forall|i: nat, v: Value|
            (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok,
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
        assert(holds_at(h, t, e, a.part(1).element(0, name, v), b.part(1).element(0, name, v), body));
    }
    assert forall|i: nat, v: Value|
        (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok by {
        assert(holds_at(h, t, e, a.part(1).element(i, name, v), b.part(1).element(i, name, v), body));
    }
    assert forall|d: nat, i: nat, v: Value|
        #![trigger (readers(d).predicate)(named(h, t)), a.part(1).element(i, name, v)]
        (readers(d).predicate)(named(h, t)) is Some implies pred(
        h.row,
        (readers(d).predicate)(named(h, t))->0,
        a.part(1).element(i, name, v),
    ) == pred(h.w, body, b.part(1).element(i, name, v)) by {
        assert(holds_at(h, t, e, a.part(1).element(i, name, v), b.part(1).element(i, name, v), body));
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
        forall|i: nat, v: Value|
            (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok,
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
proof fn lemma_quantified_pred(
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
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), fx)) is Some implies pred(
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
        forall|a: Value, b: Value| #[trigger]
            compare(e, own, p, a, b) == compare(e, own, q, a, b),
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
proof fn lemma_test_pred(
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
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
            let x = ((form::predicate_form(readers(d), fx)))->0;
            pred(h.row, x, a)
        == pred(h.w, q, b)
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
    assert forall|key: Seq<char>| key != "test"@ && key != "values"@ implies #[trigger] get(
        fy,
        key,
    ) == get(fx, key) by {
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
        forall|d: nat|
            #[trigger] form::function_form(readers(d), named(h, t)) == form::list_map_form(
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
        assert forall|i: int, v: Value| #![trigger inner_at(h.w, f, b.part(n), i, v)] {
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
        forall|d: nat|
            #[trigger] form::function_form(readers(d), named(h, t)) == form::list_filter_form(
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
        assert forall|i: int, v: Value| #![trigger inner_at(h.w, f, b.part(n), i, v)] {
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
        forall|d: nat|
            #[trigger] form::function_form(readers(d), named(h, t)) == form::bin_form(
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
    letters!["call" "lists" "args" "do" "where" "origin" "width" "at" "via" "written"];
    reveal(form::bin_form);
    assert(f is Bin);
    assert(get(fy, "width"@) == get(fx, "width"@));
    if get(t, "origin"@) is Some {
        let child = get(t, "origin"@)->0;
        lemma_part(t, Shape::Call, bound, "origin"@);
        let origin = f->Bin_origin->0;
        assert forall|n: nat| #![trigger b.part(n)] agrees_at(h, child, e, a.part(n), b.part(n), *origin) by {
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
proof fn lemma_call_term(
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
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), fx)) is Some implies term(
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
