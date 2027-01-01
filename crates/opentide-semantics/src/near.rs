//! What a term or a predicate gives where two rows are the same in the columns
//! it asks for: the same.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::depends::lemma_table;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::call;
use crate::keys::Says;
#[cfg(verus_keep_ghost)]
use crate::keys::{Reads, read_all, set};
use crate::lineage::Sides;
#[cfg(verus_keep_ghost)]
use crate::lineage::*;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::*;
#[cfg(verus_keep_ghost)]
use crate::test::test;
use crate::truth::Truth;
use crate::value::*;

verus! {

/// What all of these lemmas need.
pub open spec fn paired(
    w: World,
    v: World,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
) -> bool {
    &&& differ_in_events(w, v)
    &&& scopes_near(a, b, columns, sides)
}

/// Terms are the same where each is.
#[verifier::spinoff_prover]
pub proof fn lemma_terms_by(w: World, v: World, of: Seq<Term>, a: Scope, b: Scope)
    requires
        forall|i: int|
            0 <= i < of.len() ==> term(w, #[trigger] of[i], a.part(i as nat)) == term(
                v,
                of[i],
                b.part(i as nat),
            ),
    ensures
        terms(w, of, a) == terms(v, of, b),
{
    reveal(terms);
    reveal(term);
    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<Value>, g: spec_fn(int) -> Fate<Value>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
}

/// And so are predicates.
#[verifier::spinoff_prover]
pub proof fn lemma_preds_by(w: World, v: World, of: Seq<Predicate>, a: Scope, b: Scope)
    requires
        forall|i: int|
            0 <= i < of.len() ==> pred(w, #[trigger] of[i], a.part(i as nat)) == pred(
                v,
                of[i],
                b.part(i as nat),
            ),
    ensures
        preds(w, of, a) == preds(v, of, b),
{
    reveal(preds);
    reveal(pred);
    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<Truth>, g: spec_fn(int) -> Fate<Truth>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
}

/// And arguments.
#[verifier::spinoff_prover]
pub proof fn lemma_arguments_by(w: World, v: World, of: Seq<Argument>, a: Scope, b: Scope)
    requires
        forall|i: int|
            0 <= i < of.len() ==> ((#[trigger] of[i]) matches Argument::Term(_, x) ==> term(
                w,
                x,
                a.part(i as nat),
            ) == term(v, x, b.part(i as nat))),
        (exists|i: int| 0 <= i < of.len() && #[trigger] of[i] is Row) ==> a.row == b.row,
    ensures
        arguments(w, of, a) == arguments(v, of, b),
{
    reveal(arguments);
    reveal(term);
    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<Value>, g: spec_fn(int) -> Fate<Value>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
}

/// A call is the same where its arguments are and what it asks of an element
/// is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_call_by(
    w: World,
    v: World,
    f: Function,
    of: Seq<Term>,
    each_element: bool,
    a: Scope,
    b: Scope,
)
    requires
        w.env == v.env,
        forall|i: int|
            0 <= i < of.len() ==> term(w, #[trigger] of[i], a.part(i as nat)) == term(
                v,
                of[i],
                b.part(i as nat),
            ),
        forall|i: int, y: Value|
            #![trigger a.part(of.len()).element(i as nat, f->ListMap_name, y)]
            f matches Function::ListMap { name, make } ==> term(
                w,
                *make,
                a.part(of.len()).element(i as nat, name, y),
            ) == term(v, *make, b.part(of.len()).element(i as nat, name, y)),
        forall|i: int, y: Value|
            #![trigger a.part(of.len()).element(i as nat, f->ListFilter_name, y)]
            f matches Function::ListFilter { name, condition } ==> pred(
                w,
                *condition,
                a.part(of.len()).element(i as nat, name, y),
            ) == pred(v, *condition, b.part(of.len()).element(i as nat, name, y)),
        f matches Function::Bin { origin: Some(origin), .. } ==> term(w, *origin, a.part(of.len()))
            == term(v, *origin, b.part(of.len())),
    ensures
        term(w, Term::Call(f, of, each_element), a) == term(v, Term::Call(f, of, each_element), b),
{
    reveal(term);
    reveal(pred);
    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<Value>, g: spec_fn(int) -> Fate<Value>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
    broadcast use call_same;

}

/// The elements of a list give the same where each does.
broadcast proof fn elements_same(x: Fate<Value>, name: Text, p: Says, q: Says, a: Scope, b: Scope)
    requires
        forall|n: nat, y: Value|
            p(#[trigger] a.part(1).element(n, name, y)) == q(b.part(1).element(n, name, y)),
    ensures
        #[trigger] over_elements(x, name, p, a) == #[trigger] over_elements(x, name, q, b),
{
    reveal(over_elements);
    if let Ok(found) = x {
        let ours = |i: int| p(a.part(1).element(i as nat, name, listed(found)[i]));
        let theirs = |i: int| q(b.part(1).element(i as nat, name, listed(found)[i]));
        assert forall|i: int| 0 <= i < listed(found).len() implies #[trigger] ours(i) == theirs(
            i,
        ) by {
            let _ = a.part(1).element(i as nat, name, listed(found)[i]);
        }
        each_same(listed(found).len(), ours, theirs);
    }
}

/// Whether a predicate is the same for every element.
pub open(crate) spec fn alike_for_each(
    w: World,
    v: World,
    name: Text,
    p: Predicate,
    a: Scope,
    b: Scope,
) -> bool {
    forall|n: nat, y: Value|
        pred(w, p, #[trigger] a.part(1).element(n, name, y)) == pred(
            v,
            p,
            b.part(1).element(n, name, y),
        )
}

/// A predicate that is gives the same of a list.
proof fn lemma_over(
    w: World,
    v: World,
    x: Fate<Value>,
    name: Text,
    p: Predicate,
    a: Scope,
    b: Scope,
)
    requires
        alike_for_each(w, v, name, p, a, b),
    ensures
        over_elements(x, name, |at: Scope| pred(w, p, at), a) == over_elements(
            x,
            name,
            |at: Scope| pred(v, p, at),
            b,
        ),
{
    elements_same(x, name, |at: Scope| pred(w, p, at), |at: Scope| pred(v, p, at), a, b);
}

/// Whether what a predicate is made of is the same.
pub open(crate) spec fn made_same(w: World, v: World, p: Predicate, a: Scope, b: Scope) -> bool {
    &&& w.env == v.env
    &&& w.module == v.module
    &&& match p {
        Predicate::All(of) | Predicate::Any(of) => preds(w, of, a) == preds(v, of, b),
        Predicate::Not(p) | Predicate::Settle(p) => pred(w, *p, a) == pred(v, *p, b),
        Predicate::Lit(_) => true,
        Predicate::Present(x, _) | Predicate::Truth(x) => term(w, x, a) == term(v, x, b),
        Predicate::Some(x, name, p) | Predicate::Every(x, name, p) => {
            &&& term(w, x, a.part(0)) == term(v, x, b.part(0))
            &&& alike_for_each(w, v, name, *p, a, b)
        },
        Predicate::Test(p) => {
            &&& term(w, p.test, a.part(0)) == term(v, p.test, b.part(0))
            &&& terms(w, p.values, a.part(1)) == terms(v, p.values, b.part(1))
        },
        Predicate::Open(open) => match open.candidates {
            Some(of) => {
                let nth = candidate(w.env, open);
                0 <= nth < of.len() ==> pred(w, of[nth], a) == pred(v, of[nth], b)
            },
            None => true,
        },
    }
}

/// A predicate of elements is the same where what it is made of is.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_pred_elements(w: World, v: World, p: Predicate, a: Scope, b: Scope)
    requires
        made_same(w, v, p, a, b),
        p is Some || p is Every,
    ensures
        pred(w, p, a) == pred(v, p, b),
{
    hide(candidate);
    reveal(pred);
    reveal(term);
    broadcast use elements_same;

    match p {
        Predicate::Some(x, name, of) => {
            lemma_over(w, v, term(w, x, a.part(0)), name, *of, a, b);
            assert(alike_for_each(w, v, name, *of, a, b));
        },
        Predicate::Every(x, name, of) => {
            lemma_over(w, v, term(w, x, a.part(0)), name, *of, a, b);
            assert(alike_for_each(w, v, name, *of, a, b));
        },
        _ => {},
    }
}

/// So is one of many.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_pred_many(w: World, v: World, p: Predicate, a: Scope, b: Scope)
    requires
        made_same(w, v, p, a, b),
        p is All || p is Any,
    ensures
        pred(w, p, a) == pred(v, p, b),
{
    hide(candidate);
    reveal(pred);
    reveal(preds);
}

/// So is one of terms.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_pred_terms(w: World, v: World, p: Predicate, a: Scope, b: Scope)
    requires
        made_same(w, v, p, a, b),
        p is Present || p is Truth || p is Test,
    ensures
        pred(w, p, a) == pred(v, p, b),
{
    hide(candidate);
    reveal(pred);
    reveal(term);
    reveal(terms);
}

/// So is one of another, or of nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_pred_one(w: World, v: World, p: Predicate, a: Scope, b: Scope)
    requires
        made_same(w, v, p, a, b),
        p is Not || p is Settle || p is Lit || p is Open,
    ensures
        pred(w, p, a) == pred(v, p, b),
{
    hide(candidate);
    reveal(pred);
}

/// A term.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_term(
    w: World,
    v: World,
    x: Term,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Term(x), columns, sides),
    ensures
        term(w, x, a) == term(v, x, b),
    decreases w.left, x, 1nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    reveal(term);
    reveal(first_case);
    reveal(arguments);
    reveal(pred);
    broadcast use {good_and, good_one};

    let of = Part::Term(x);
    if !(x is Scalar) {
        lemma_good_parts(w, v, of, columns, sides);
    }
    match x {
        Term::Field(name, side) => {
            lemma_field(w, v, name, side, a, b, columns, sides);
        },
        Term::Held(name, side) => {
            lemma_held(w, v, name, side, a, b, columns, sides);
        },
        Term::Call(f, args, each_element) => {
            lemma_call(w, v, f, args, each_element, a, b, columns, sides);
        },
        Term::Choose(cases, otherwise) => {
            good_flat(w, v, each_case(cases), columns, sides);
            assert(all_good(w, v, each_case(cases).flatten(), columns, sides));
            lemma_first_case(w, v, cases, a, b, 0, columns, sides);
            if let Some(x) = otherwise {
                assert(all_good(w, v, one_term(*x), columns, sides));
                assert(one_term(*x)[0].0 == Part::Term(*x));
                lemma_term(w, v, *x, a.part(cases.len()), b.part(cases.len()), columns, sides);
            }
        },
        Term::Bool(p) => {
            assert(parts(of)[0].0 == Part::Predicate(*p));
            lemma_pred(w, v, *p, a, b, columns, sides);
        },
        Term::Scalar(plan, name, params) => {
            lemma_scalar(w, v, *plan, name, params, a, b, columns, sides);
        },
        Term::Row | Term::Columns => {
            assert(asks(of, None).within(columns)) by {
                reveal(good);
            }
            lemma_whole(of, a, b, columns, sides);
        },
        Term::Opaque(ask) => {
            assert(all_good(w, v, each_argument(ask.args).flatten(), columns, sides));
            good_flat(w, v, each_argument(ask.args), columns, sides);
            if exists|i: int| 0 <= i < ask.args.len() && #[trigger] ask.args[i] is Row {
                assert(asks(of, None).within(columns)) by {
                    reveal(good);
                }
                lemma_whole(of, a, b, columns, sides);
            }
            lemma_arguments(w, v, ask.args, a, b, columns, sides);
        },
        Term::Open(open) => {
            if let Some(all) = open.candidates {
                let nth = candidate(w.env, open);
                if 0 <= nth < all.len() {
                    assert(parts(of)[nth].0 == Part::Term(all[nth]));
                    lemma_term(w, v, all[nth], a, b, columns, sides);
                }
            }
        },
        _ => {},
    }
}

/// A name.
proof fn lemma_field(
    w: World,
    v: World,
    name: Text,
    side: Option<Text>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Term(Term::Field(name, side)), columns, sides),
    ensures
        term(w, Term::Field(name, side), a) == term(v, Term::Field(name, side), b),
{
    hide(agree);
    hide(asks);
    hide(near);
    reveal(term);
    lemma_named(w, v, Term::Field(name, side), name, side, a, b, columns, sides);
}

/// A name as the row has it.
proof fn lemma_held(
    w: World,
    v: World,
    name: Text,
    side: Option<Text>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Term(Term::Held(name, side)), columns, sides),
    ensures
        term(w, Term::Held(name, side), a) == term(v, Term::Held(name, side), b),
{
    hide(agree);
    hide(asks);
    hide(near);
    reveal(term);
    lemma_named(w, v, Term::Held(name, side), name, side, a, b, columns, sides);
}

/// The column that a name reads is the same in both.
proof fn lemma_named(
    w: World,
    v: World,
    x: Term,
    name: Text,
    side: Option<Text>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        x == Term::Field(name, side) || x == Term::Held(name, side),
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Term(x), columns, sides),
    ensures
        side is None ==> column(Value::Map(a.row), name) == column(Value::Map(b.row), name),
        side matches Some(s) ==> a.of.contains_key(s) == b.of.contains_key(s) && (a.of.contains_key(
            s,
        ) ==> column(Value::Map(a.of[s]), name) == column(Value::Map(b.of[s]), name)),
{
    hide(agree);
    hide(asks);
    hide(near);
    let of = Part::Term(x);
    lemma_asks_own(of, side);
    assert(stems(name).within(asks(of, side))) by {
        assert forall|c: Text| #[trigger] stems(name).names.contains(c) implies asks(
            of,
            side,
        ).names.contains(c) by {
            assert(asks_itself(of, side, c));
        }
    }
    match side {
        None => {
            assert(stems(name).within(columns));
            lemma_column(a.row, b.row, columns, name);
        },
        Some(s) => {
            assert(asks(of, Some(s)).within(sides(s)));
            if a.of.contains_key(s) {
                assert(b.of.dom().contains(s));
                lemma_column(a.of[s], b.of[s], sides(s), name);
            }
        },
    }
}

/// What asks for the whole row.
proof fn lemma_whole(of: Part, a: Scope, b: Scope, columns: Columns, sides: Sides)
    requires
        scopes_near(a, b, columns, sides),
        asks(of, None).within(columns),
        asks_whole(of, None),
    ensures
        a.row == b.row,
{
    hide(asks);
    lemma_asks_own(of, None);
}

/// A call of a function.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_call(
    w: World,
    v: World,
    f: Function,
    args: Seq<Term>,
    each_element: bool,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        all_good(w, v, some_terms(args) + function_parts(f), columns, sides),
    ensures
        term(w, Term::Call(f, args, each_element), a) == term(
            v,
            Term::Call(f, args, each_element),
            b,
        ),
    decreases w.left, Term::Call(f, args, each_element), 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    broadcast use {good_and, good_one};

    let x = Term::Call(f, args, each_element);
    assert(x->Call_0 == f && x->Call_1 == args);
    assert forall|i: int| 0 <= i < args.len() implies term(w, #[trigger] args[i], a.part(i as nat))
        == term(v, args[i], b.part(i as nat)) by {
        assert(some_terms(args)[i].0 == Part::Term(args[i]));
        lemma_term(w, v, args[i], a.part(i as nat), b.part(i as nat), columns, sides);
    }
    let own = a.part(args.len());
    let its = b.part(args.len());
    match f {
        Function::ListMap { name, make } => {
            assert(function_parts(f)[0].0 == Part::Term(*make));
            assert forall|i: int, y: Value| #[trigger]
                term(w, *make, own.element(i as nat, name, y)) == term(
                    v,
                    *make,
                    its.element(i as nat, name, y),
                ) by {
                lemma_term(
                    w,
                    v,
                    *make,
                    own.element(i as nat, name, y),
                    its.element(i as nat, name, y),
                    columns,
                    sides,
                );
            }
        },
        Function::ListFilter { name, condition } => {
            assert(function_parts(f)[0].0 == Part::Predicate(*condition));
            assert forall|i: int, y: Value| #[trigger]
                pred(w, *condition, own.element(i as nat, name, y)) == pred(
                    v,
                    *condition,
                    its.element(i as nat, name, y),
                ) by {
                lemma_pred(
                    w,
                    v,
                    *condition,
                    own.element(i as nat, name, y),
                    its.element(i as nat, name, y),
                    columns,
                    sides,
                );
            }
        },
        Function::Bin { origin: Some(origin), .. } => {
            assert(function_parts(f)[0].0 == Part::Term(*origin));
            lemma_term(w, v, *origin, own, its, columns, sides);
        },
        _ => {},
    }
    lemma_call_by(w, v, f, args, each_element, a, b);
}

/// The one value of a plan.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scalar(
    w: World,
    v: World,
    plan: Plan,
    name: Text,
    params: Seq<(Text, Term)>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Term(Term::Scalar(Box::new(plan), name, params)), columns, sides),
    ensures
        term(w, Term::Scalar(Box::new(plan), name, params), a) == term(
            v,
            Term::Scalar(Box::new(plan), name, params),
            b,
        ),
    decreases w.left, Term::Scalar(Box::new(plan), name, params), 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    hide(set);
    reveal(term);
    reveal(table);
    reveal(sets);
    let x = Term::Scalar(Box::new(plan), name, params);
    lemma_good_scalar(w, v, plan, name, params, columns, sides);
    lemma_set(w, v, params, Seq::empty(), a.part(0), b.part(0), columns, sides);
    if let Ok(given) = set(Seq::empty(), sets(w, params), a.part(0)) {
        let one = Scope { row: Seq::empty(), ..a.part(1).given(given) };
        assert(a.of =~= b.of) by {
            assert forall|side: Text| #[trigger] a.of.contains_key(side) implies a.of[side]
                == b.of[side] by {
                assert(sides(side).whole);
                assert(near(a.of[side], b.of[side], sides(side)));
                assert(a.of[side] == b.of[side]) by {
                    reveal(near);
                }
            }
            assert(a.of.dom() == b.of.dom());
        }
        assert(one == Scope { row: Seq::empty(), ..b.part(1).given(given) });
        lemma_table(w, v, plan, one, stems(name));
        if let (Ok(rows), Ok(others)) = (table(w, plan, one), table(v, plan, one)) {
            if rows.len() > 0 {
                let site = a.site.at(Crumb::Part(2));
                assert(is_order(Seq::new(rows.len(), |i: int| i), rows.len()));
                assert(is_order(picked(w.env, site, rows.len()), rows.len()));
                let i = picked(w.env, site, rows.len())[0];
                assert(shuffled(w.env, site, rows)[0] == rows[i]);
                assert(shuffled(w.env, site, others)[0] == others[i]);
                assert(near(rows[i].row, others[i].row, stems(name)));
                lemma_column(rows[i].row, others[i].row, stems(name), name);
            }
        }
    }
}

/// The columns a row is given.
#[verifier::spinoff_prover]
pub proof fn lemma_set(
    w: World,
    v: World,
    of: Seq<(Text, Term)>,
    row: Record,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        all_good(w, v, set_terms(of), columns, sides),
    ensures
        set(row, sets(w, of), a) == set(row, sets(v, of), b),
    decreases w.left, of, 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    reveal(sets);
    reveal(term);
    broadcast use {good_one, each_same};

    let ours = sets(w, of).map_values(|s: (Text, Reads)| s.1);
    let theirs = sets(v, of).map_values(|s: (Text, Reads)| s.1);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] ours[i](a.part(i as nat))
        == theirs[i](b.part(i as nat)) by {
        assert(set_terms(of)[i].0 == Part::Term(of[i].1));
        lemma_term(w, v, of[i].1, a.part(i as nat), b.part(i as nat), columns, sides);
    }
    assert(read_all(ours, a) == read_all(theirs, b));
    if let Ok(values) = read_all(ours, a) {
        assert(Seq::new(of.len(), |i: int| (sets(w, of)[i].0, values[i])) =~= Seq::new(
            of.len(),
            |i: int| (sets(v, of)[i].0, values[i]),
        ));
    }
}

/// The first case that holds.
#[verifier::spinoff_prover]
proof fn lemma_first_case(
    w: World,
    v: World,
    cases: Seq<(Predicate, Term)>,
    a: Scope,
    b: Scope,
    i: nat,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        forall|i: int|
            0 <= i < cases.len() ==> all_good(w, v, #[trigger] each_case(cases)[i], columns, sides),
    ensures
        first_case(w, cases, a, i) == first_case(v, cases, b, i),
    decreases w.left, cases, cases.len() - i,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    reveal(first_case);
    reveal(term);
    reveal(pred);
    broadcast use good_one;

    if i < cases.len() {
        let c = cases[i as int];
        let its = each_case(cases)[i as int];
        assert(its[0].0 == Part::Predicate(c.0));
        assert(its[1].0 == Part::Term(c.1));
        lemma_pred(w, v, c.0, a.part(i), b.part(i), columns, sides);
        lemma_term(w, v, c.1, a.part(i), b.part(i), columns, sides);
        lemma_first_case(w, v, cases, a, b, i + 1, columns, sides);
    }
}

/// The arguments of a box.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_arguments(
    w: World,
    v: World,
    args: Seq<Argument>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        forall|i: int|
            0 <= i < args.len() ==> all_good(
                w,
                v,
                #[trigger] each_argument(args)[i],
                columns,
                sides,
            ),
        (exists|i: int| 0 <= i < args.len() && #[trigger] args[i] is Row) ==> a.row == b.row,
    ensures
        arguments(w, args, a) == arguments(v, args, b),
    decreases w.left, args, 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    broadcast use good_one;

    assert forall|i: int| 0 <= i < args.len() implies ((#[trigger] args[i]) matches Argument::Term(
        _,
        x,
    ) ==> term(w, x, a.part(i as nat)) == term(v, x, b.part(i as nat))) by {
        if let Argument::Term(_, x) = args[i] {
            assert(each_argument(args)[i][0].0 == Part::Term(x));
            lemma_term(w, v, x, a.part(i as nat), b.part(i as nat), columns, sides);
        }
    }
    lemma_arguments_by(w, v, args, a, b);
}

/// Some terms.
#[verifier::spinoff_prover]
pub proof fn lemma_terms(
    w: World,
    v: World,
    of: Seq<Term>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        all_good(w, v, some_terms(of), columns, sides),
    ensures
        terms(w, of, a) == terms(v, of, b),
    decreases w.left, of, 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    broadcast use good_one;

    assert forall|i: int| 0 <= i < of.len() implies term(w, #[trigger] of[i], a.part(i as nat))
        == term(v, of[i], b.part(i as nat)) by {
        assert(some_terms(of)[i].0 == Part::Term(of[i]));
        lemma_term(w, v, of[i], a.part(i as nat), b.part(i as nat), columns, sides);
    }
    lemma_terms_by(w, v, of, a, b);
}

/// Some predicates.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_preds(
    w: World,
    v: World,
    of: Seq<Predicate>,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        all_good(w, v, some_predicates(of), columns, sides),
    ensures
        preds(w, of, a) == preds(v, of, b),
    decreases w.left, of, 0nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    broadcast use good_one;

    assert forall|i: int| 0 <= i < of.len() implies pred(w, #[trigger] of[i], a.part(i as nat))
        == pred(v, of[i], b.part(i as nat)) by {
        assert(some_predicates(of)[i].0 == Part::Predicate(of[i]));
        lemma_pred(w, v, of[i], a.part(i as nat), b.part(i as nat), columns, sides);
    }
    lemma_preds_by(w, v, of, a, b);
}

/// A predicate of the elements of a list.
#[verifier::spinoff_prover]
proof fn lemma_elements(
    w: World,
    v: World,
    name: Text,
    p: Predicate,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Predicate(p), columns, sides),
    ensures
        alike_for_each(w, v, name, p, a, b),
    decreases w.left, p, 2nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);

    assert forall|n: nat, y: Value|
        pred(w, p, #[trigger] a.part(1).element(n, name, y)) == pred(
            v,
            p,
            b.part(1).element(n, name, y),
        ) by {
        lemma_pred(
            w,
            v,
            p,
            a.part(1).element(n, name, y),
            b.part(1).element(n, name, y),
            columns,
            sides,
        );
    }
}

/// A predicate.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_pred(
    w: World,
    v: World,
    p: Predicate,
    a: Scope,
    b: Scope,
    columns: Columns,
    sides: Sides,
)
    requires
        paired(w, v, a, b, columns, sides),
        good(w, v, Part::Predicate(p), columns, sides),
    ensures
        pred(w, p, a) == pred(v, p, b),
    decreases w.left, p, 1nat,
{
    hide(agree);
    hide(asks);
    hide(near);
    hide(good);
    broadcast use {good_and, good_one};

    let of = Part::Predicate(p);
    lemma_good_parts(w, v, of, columns, sides);
    match p {
        Predicate::All(all) | Predicate::Any(all) => {
            lemma_preds(w, v, all, a, b, columns, sides);
        },
        Predicate::Not(p) | Predicate::Settle(p) => {
            assert(parts(of)[0].0 == Part::Predicate(*p));
            lemma_pred(w, v, *p, a, b, columns, sides);
        },
        Predicate::Present(x, _) | Predicate::Truth(x) => {
            assert(parts(of)[0].0 == Part::Term(x));
            lemma_term(w, v, x, a, b, columns, sides);
        },
        Predicate::Some(x, name, p) | Predicate::Every(x, name, p) => {
            assert(parts(of)[0].0 == Part::Term(x));
            assert(parts(of)[1].0 == Part::Predicate(*p));
            lemma_term(w, v, x, a.part(0), b.part(0), columns, sides);
            lemma_elements(w, v, name, *p, a, b, columns, sides);
        },
        Predicate::Test(t) => {
            assert(all_good(w, v, one_term(t.test) + some_terms(t.values), columns, sides));
            assert(one_term(t.test)[0].0 == Part::Term(t.test));
            lemma_term(w, v, t.test, a.part(0), b.part(0), columns, sides);
            lemma_terms(w, v, t.values, a.part(1), b.part(1), columns, sides);
        },
        Predicate::Open(open) => {
            if let Some(all) = open.candidates {
                let nth = candidate(w.env, open);
                if 0 <= nth < all.len() {
                    assert(parts(of)[nth].0 == Part::Predicate(all[nth]));
                    lemma_pred(w, v, all[nth], a, b, columns, sides);
                }
            }
        },
        Predicate::Lit(_) => {},
    }
    match p {
        Predicate::Some(..) | Predicate::Every(..) => lemma_pred_elements(w, v, p, a, b),
        Predicate::All(_) | Predicate::Any(_) => lemma_pred_many(w, v, p, a, b),
        Predicate::Present(..) | Predicate::Truth(_) | Predicate::Test(_) => lemma_pred_terms(
            w,
            v,
            p,
            a,
            b,
        ),
        _ => lemma_pred_one(w, v, p, a, b),
    }
}

} // verus!
