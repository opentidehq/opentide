//! What `regex` tests: whether a pattern is found in the text of a field. Splunk tests a field of
//! several values as one text, with a line feed between them.
use super::Val;
use super::finds::matches;
#[cfg(verus_keep_ghost)]
use super::finds::{is_found, one_found};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, lemma_typed_text, side};
#[cfg(verus_keep_ghost)]
use super::{Meant, as_splunk_holds, told_val};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_arguments_give;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::finds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::stages::rows::{some_match, tested_text, texts_held};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::terms::text_of;
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_call_gives, lemma_plain_names};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_not_tells, lemma_text_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function, origin_given, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// Whether a pattern is found in what a field holds, or is not where `not`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) ==> true_when(w, r, at, some_match(pattern@, a.v) != not),
)]
pub(in crate::spl) fn tested(of: &Val, pattern: &str, not: bool) -> Predicate {
    let plain = of.plain();
    let text = if of.list { in_lines(plain) } else { plain };
    proof_decl! { let ghost own = text; }
    let found = matches(text, pattern);
    proof_decl! { let ghost bare = found; }
    let r = if not { unless(found) } else { found };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) implies true_when(w, r, at, some_match(pattern@, a.v) != not) by {
            let u = if of.list { lines(side(a)) } else { side(a) };
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            assert(worth(w, own, at, u));
            assert(true_when(w, bare, at, one_found(u, pattern@)));
            lemma_tested(*of, w, at, a, pattern@);
        }
    }
    r
}

/// A field as one text, which is the one that `regex` tests.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) ==> worth(w, r, at, one_line(*of, a.v))
                && as_text(one_line(*of, a.v)) == tested_text(a.v),
)]
pub(in crate::spl) fn as_one_text(of: &Val) -> Term {
    let plain = of.plain();
    let r = if of.list { in_lines(plain) } else { plain };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) implies worth(w, r, at, one_line(*of, a.v))
                && as_text(one_line(*of, a.v)) == tested_text(a.v) by {
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            if a.v is Missing {
                assert(tested_text(a.v) is None);
            } else {
                lemma_one_text(*of, w, at, a);
                let items = listed(one(side(a)));
                if !of.list {
                    assert(items[0] == side(a)) by {
                        lemma_no_list(*of, w, at, a);
                    }
                }
            }
        }
    }
    r
}

/// The values of a field with a line feed between them.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, lines(v)),
)]
pub(in crate::spl) fn in_lines(of: Term) -> Term {
    let feed = Term::text("\n");
    proof_decl! { let ghost terms = seq![of, feed]; }
    let args = vec![of, feed];
    proof! { assert(args@ =~= terms); }
    let r = Term::call("join", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, terms[0], at, v) implies worth(w, r, at, lines(v)) by {
            lemma_text_worth(w, terms[1], at, "\n"@);
            let values = seq![v, Value::Str("\n"@)];
            assert forall|x: means::Term| #[trigger] crate::made::says_term(r.formal(), x) implies gives(w, x, at, lines(v)) by {
                let f = x->Call_0;
                lemma_plain_names("join"@, crate::made::each(terms), f);
                assert forall|i: int| 0 <= i < terms.len() implies worth(w, #[trigger] terms[i], at, values[i]) by {
                    assert(i == 0 || i == 1);
                }
                lemma_arguments_give(w, terms, x->Call_1, at, values);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, f, values, false, inner) == Ok::<Value, Stop>(lines(v)) by {
                    lemma_join(w.env, v, inner);
                }
                lemma_call_gives(w, f, x->Call_1, false, at, values, lines(v));
            }
        }
    }
    r
}

/// Where a condition does not hold.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, holds: bool| #[trigger] true_when(w, of, at, holds) ==> true_when(w, r, at, !holds),
)]
fn unless(of: Predicate) -> Predicate {
    proof_decl! { let ghost one = of; }
    let settled = Predicate::settle(of);
    proof_decl! { let ghost kept = settled; }
    let r = Predicate::not(settled);
    proof! {
        assert forall|w: World, at: Scope, holds: bool| #[trigger] true_when(w, one, at, holds) implies true_when(w, r, at, !holds) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, !holds) by {
                let q = *p->Not_0;
                assert(says(kept.formal(), q));
                assert(says(one.formal(), *q->Settle_0));
                lemma_not_tells(w, *q->Settle_0, at, holds);
            }
        }
    }
    r
}

verus! {

/// What the term of a field as one text is worth.
pub(in crate::spl) open spec fn one_line(of: Val, v: Value) -> Value {
    if of.list {
        lines(super::as_tested(of.kind, v))
    } else {
        super::as_tested(of.kind, v)
    }
}

/// The texts of some values with a line feed between them; none where one has no text.
pub(in crate::spl) open spec fn lines(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        match all_texts(listed(v)) {
            Some(parts) => Value::Str(joined(parts, "\n"@)),
            None => Value::Missing,
        }
    }
}

/// What the call gives.
proof fn lemma_join(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Join, seq![v, Value::Str("\n"@)], false, inner) == Ok::<
            Value,
            Stop,
        >(lines(v)),
{
    reveal(call);
    reveal(function);
    let f = means::Function::Join;
    let args = seq![v, Value::Str("\n"@)];
    assert(args[0] == v && args[1] == Value::Str("\n"@));
    assert(as_text(args[1]) == Some("\n"@));
    assert(origin_given(f, inner) is None);
    assert(some_missing(args) == (v is Missing));
    if !(v is Missing) {
        assert(function(e, f, args, inner) == Ok::<Value, Stop>(lines(v)));
    }
}

/// Every value has a text, so all have.
pub(in crate::spl) proof fn lemma_all_texts(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> as_text(#[trigger] items[i]) is Some,
    ensures
        all_texts(items) == Some(items.map_values(|x: Value| as_text(x)->0)),
    decreases items.len(),
{
    let texts = items.map_values(|x: Value| as_text(x)->0);
    if items.len() > 0 {
        let less = items.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies as_text(#[trigger] less[i]) is Some by {
            assert(less[i] == items[i]);
        }
        lemma_all_texts(less);
        assert(as_text(items[items.len() - 1]) is Some);
        assert(texts =~= less.map_values(|x: Value| as_text(x)->0).push(as_text(items.last())->0));
    } else {
        assert(texts =~= Seq::<Text>::empty());
    }
}

/// The text that is tested.
#[verifier::spinoff_prover]
proof fn lemma_one_text(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        as_splunk_holds(a.v),
        !(a.v is Missing),
    ensures
        tested_text(a.v) is Some,
        of.list ==> lines(side(a)) == Value::Str(tested_text(a.v)->0),
        !of.list ==> listed(one(side(a))).len() == 1 && as_text(listed(one(side(a)))[0])
            == tested_text(a.v),
{
    reveal_strlit("\n");
    assert("\n"@ =~= seq!['\n']);
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    let items = listed(one(side(a)));
    let held = texts_held(a.v);
    assert(one(a.v) == a.v);
    assert(items.len() == held.len()) by {
        lemma_typed_text(of, w, at, a, 0);
    }
    assert forall|i: int| 0 <= i < items.len() implies as_text(#[trigger] items[i]) is Some
        && held[i] == as_text(items[i]) by {
        lemma_typed_text(of, w, at, a, i);
        assert(held[i] == text_of(listed(a.v)[i]));
    }
    lemma_all_texts(items);
    let texts = held.map_values(|t: Option<Text>| t->0);
    assert(texts =~= items.map_values(|x: Value| as_text(x)->0));
}

/// The pattern is found in the text where the meaning says so.
#[verifier::spinoff_prover]
proof fn lemma_tested(of: Val, w: World, at: Scope, a: Meant, p: Text)
    requires
        told_val(of, w, at, a),
        as_splunk_holds(a.v),
    ensures
        one_found(
            if of.list {
                lines(side(a))
            } else {
                side(a)
            },
            p,
        ) == some_match(p, a.v),
{
    hide(tested_text);
    hide(told_val);
    let u = if of.list {
        lines(side(a))
    } else {
        side(a)
    };
    if a.v is Missing {
        lemma_side(of, w, at, a);
        assert(tested_text(a.v) is None) by {
            reveal(tested_text);
        }
    } else {
        lemma_one_text(of, w, at, a);
        let t = tested_text(a.v)->0;
        let all = listed(one(u));
        if of.list {
            assert(all =~= seq![u]);
            assert(as_text(u) == Some(t));
        }
        assert(is_found(all[0], p) == finds(p, t));
    }
}

} // verus!
