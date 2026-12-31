//! What a place, a key and a label of a path pick of a value.
//!
//! What is proved: each always has some value, whatever the value it picks of
//! (`beside::answers`), so that a column of such a path stops no row. Which value it is, is
//! pending (#5246).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, chosen, function, get, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::{answers, gives_some, lemma_value_in, value_in};
#[cfg(verus_keep_ghost)]
use super::expr::{lemma_placed_true, lemma_placed_worth};
use super::fields::got;
use super::gathering::list_call;
#[cfg(verus_keep_ghost)]
use super::gathering::{all_in, lemma_gathering};
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, is_filtered, lemma_arguments_give, lemma_call_gives, lemma_call_worth,
    lemma_filtered_made,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each, lemma_usual, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::tested::{How, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_each, lemma_plain_gives, lemma_text_worth, tells,
    true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Truth;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The value as a list.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        answers(base) ==> answers(r),
)]
fn as_list(base: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = base; }
    let args = vec![base];
    proof! {
        letters!["list" "list_concat" "list_distinct"];
        assert(args@ =~= seq![given]);
    }
    let made = list_call("list_concat", args);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        if answers(given) {
            assert forall|w: World, s: Scope| #[trigger] gives_some(w, r, s) by {
                assert(gives_some(w, given, s));
                let v = choose|v: Value| #[trigger] worth(w, given, s, v);
                let all = Value::List(all_in(seq![v]));
                lemma_gathering(w.env, seq![v]);
                lemma_call_worth(w, bare, means::Function::ListConcat, seq![given], s, seq![v], all);
                lemma_placed_worth(w, r, bare, s, all);
            }
        }
    }
    r
}

/// A number that is written.
#[verus_spec(r =>
    ensures
        answers(r),
)]
fn number(n: i64) -> Term {
    let r = Term::constant(Constant::Int(n));
    proof! {
        assert forall|w: World, s: Scope| #[trigger] gives_some(w, r, s) by {
            lemma_constant_worth(w, Constant::Int(n), r, s);
        }
    }
    r
}

/// A text that is written.
#[verus_spec(r =>
    ensures
        answers(r),
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)),
)]
fn text(of: &str) -> Term {
    let r = Term::text(of);
    proof! {
        assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)) by {
            lemma_text_worth(w, r, s, of@);
        }
        assert forall|w: World, s: Scope| #[trigger] gives_some(w, r, s) by {
            assert(worth(w, r, s, Value::Str(of@)));
        }
    }
    r
}

/// An element of a list. As a list: a column with one message is that message, of which
/// `get` of a number would read a key.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        answers(base) ==> answers(r),
)]
pub(super) fn place(base: Term, n: i64, at: ByteSpan) -> Term {
    got(as_list(base, at), number(n), at)
}

/// What a map has under a key. "Map access refers to multiple values" under a repeated
/// field, and "will deterministic return the first value".
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        answers(base) ==> answers(r),
)]
pub(super) fn key(base: Term, of: &str, at: ByteSpan) -> Term {
    let under = got(base, text(of), at);
    got(as_list(under, at), number(0), at)
}

verus! {

/// What a key gives of a value.
pub(super) open spec fn had(v: Value, key: Value) -> Value {
    if v is Missing || key is Missing {
        Value::Missing
    } else {
        get(v, key)
    }
}

/// `get` gives that of any value and any key.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_had(e: Env, v: Value, key: Value)
    ensures
        comes_out(e, means::Function::Get, seq![v, key], had(v, key)),
{
    reveal(call);
    reveal(function);
    let of = seq![v, key];
    assert(of[0] == v && of[1] == key);
    if v is Missing || key is Missing {
        assert(some_missing(of));
    } else {
        assert(!some_missing(of));
    }
}

/// How a test with no options but `missing: false` compares.
spec fn plain_how() -> How {
    How { all: false, every: None, negated: false, missing: Truth::False, converted: None }
}

/// Whether a label with this value under `key` is the one asked for.
spec fn names_it(w: World, tested: Term, s: Scope, key: Text, entry: Value) -> bool {
    passes(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        Case::Exact,
        plain_how(),
        value_in(w, tested, s.element(0, "$label"@, entry)),
        seq![Value::Str(key)],
    )
}

/// The labels of a value that a test holds for: none where it is missing.
spec fn labels_of(v: Value, hold: spec_fn(Value) -> bool) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(
            chosen(listed(v), Seq::new(listed(v).len(), |i: int| Value::Bool(hold(listed(v)[i])))),
        )
    }
}

/// `list_filter` of any value.
#[verifier::spinoff_prover]
proof fn lemma_filter_call(
    e: Env,
    name: Text,
    condition: Box<means::Predicate>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        forall|i: int|
            0 <= i < listed(v).len() ==> #[trigger] inner(i, listed(v)[i]) == Ok::<Value, Stop>(
                Value::Bool(hold(listed(v)[i])),
            ),
    ensures
        call(e, means::Function::ListFilter { name, condition }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(labels_of(v, hold)),
{
    reveal(call);
    reveal(function);
    let items = listed(v);
    let of = seq![v];
    assert(of[0] == v);
    if v is Missing {
        assert(some_missing(of));
    } else {
        assert(!some_missing(of));
        let g = |i: int| inner(i, listed(v)[i]);
        lemma_each(items.len(), g);
        if let Ok(all) = each_fate(items.len(), g) {
            assert forall|i: int| 0 <= i < all.len() implies all[i] == Value::Bool(
                hold(items[i]),
            ) by {
                assert(g(i) == Ok::<Value, Stop>(all[i]));
            }
            assert(all =~= Seq::new(items.len(), |i: int| Value::Bool(hold(items[i]))));
        }
    }
}

/// The labels that a predicate keeps, whatever the value.
proof fn lemma_labels_worth(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, v),
        forall|i: int|
            0 <= i < listed(v).len() ==> true_when(
                w,
                holds,
                at.element(0, name, #[trigger] listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        worth(w, r, at, labels_of(v, hold)),
{
    let items = listed(v);
    let kept = labels_of(v, hold);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        kept,
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let p = g->condition;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            g,
            seq![v],
            false,
            inner_of(w, g, here),
        ) == Ok::<Value, Stop>(kept) by {
            let inner = inner_of(w, g, here);
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] inner(i, items[i])
                == Ok::<Value, Stop>(Value::Bool(hold(items[i]))) by {
                let there = at.element(0, name, items[i]);
                assert(true_when(w, holds, there, hold(items[i])));
                assert(tells(w, *p, there, hold(items[i])));
                reveal(tells);
                assert(alike(here.element(i as nat, name, items[i]), there));
            }
            lemma_filter_call(w.env, name, p, v, inner, hold);
        }
        lemma_call_gives(w, g, xs, at, seq![v], kept);
    }
}

} // verus!

/// The entries of a list of labels under a key.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        answers(base) ==> answers(r),
)]
fn entries(base: Term, of: &str, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = base; }
    let entry = Term::element("$label");
    proof_decl! { let ghost one = entry; }
    let tested = got(entry, text("key"), at);
    proof_decl! { let ghost named = tested; }
    let keys = vec![text(of)];
    proof_decl! { let ghost asked = keys@; }
    let test = Predicate::test(tested, Op::Eq(None), keys, Truth::False);
    proof_decl! { let ghost bare_test = test; }
    let is_key = test.at(at, &[]);
    proof_decl! { let ghost holds = is_key; }
    let args = vec![base];
    proof! { assert(args@ =~= seq![given]); }
    let first = Term::call("list_filter", args);
    proof_decl! { let ghost a = first; }
    let second = first.with("as", "$label");
    proof_decl! { let ghost b = second; }
    let kept = second.with("where", is_key);
    proof_decl! { let ghost bare = kept; }
    proof! { lemma_filtered_made(a, b, kept, given, "$label"@, holds); }
    let r = kept.at(at, &[]);
    proof! {
        if answers(given) {
            assert forall|w: World, s: Scope| #[trigger] gives_some(w, r, s) by {
                assert(gives_some(w, given, s));
                let v = choose|v: Value| #[trigger] worth(w, given, s, v);
                let hold = |u: Value| names_it(w, named, s, of@, u);
                assert forall|i: int| 0 <= i < listed(v).len() implies true_when(
                    w, holds, s.element(0, "$label"@, #[trigger] listed(v)[i]), hold(listed(v)[i])) by {
                    let u = listed(v)[i];
                    let there = s.element(0, "$label"@, u);
                    assert(worth(w, one, there, u)) by {
                        lemma_plain_gives(w, means::Term::Element("$label"@), there, u);
                    }
                    assert(gives_some(w, one, there));
                    assert(gives_some(w, named, there));
                    let k = choose|k: Value| #[trigger] worth(w, named, there, k);
                    assert forall|p: means::Predicate| #[trigger] says(bare_test.formal(), p) implies tells(w, p, there, hold(u)) by {
                        lemma_usual(bare_test.formal(), named.formal(), Op::Eq(None), each(asked), Truth::False.chosen(), p);
                        crate::made::Reads::lemma_reads(Truth::False);
                        let t = p->Test_0;
                        lemma_value_in(w, named, t.test, there, there, k);
                        assert(each(asked)->List_0[0] == asked[0].formal());
                        assert(made_so(p, named, Op::Eq(None), asked, plain_how()));
                        assert(worth(w, asked[0], there, Value::Str(of@)));
                        lemma_made_so_tells(w, p, named, Op::Eq(None), asked, plain_how(), there, k, seq![Value::Str(of@)]);
                    }
                    lemma_placed_true(w, holds, bare_test, there, hold(u));
                }
                lemma_labels_worth(w, bare, given, "$label"@, holds, s, v, hold);
                lemma_placed_worth(w, r, bare, s, labels_of(v, hold));
            }
        }
    }
    r
}

/// The value of the first label with a key.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        answers(base) ==> answers(r),
)]
pub(super) fn label(base: Term, of: &str, at: ByteSpan) -> Term {
    let values = got(entries(base, of, at), text("value"), at);
    got(values, number(0), at)
}
