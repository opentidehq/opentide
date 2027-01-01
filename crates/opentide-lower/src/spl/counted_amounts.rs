//! The values of a field as numbers are read of them: a text without the blanks around it.
//!
//! What is proved: Splunk reads ` 7` as 7, and a module as no number. Of a field whose values may
//! be texts an aggregate reads each text without the blanks at its ends, and every other value as
//! it is ([`amounts`]). The numbers among those are Splunk's ([`lemma_amounts`]).
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{present, trimmed_end, trimmed_start, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cells::lemma_same_filter;
#[cfg(verus_keep_ghost)]
use super::counted_flow::lemma_all_kept;
#[cfg(verus_keep_ghost)]
use super::counted_sums::{are_bare, are_unclocked, is_bare};
use super::expression::texted::without;
#[cfg(verus_keep_ghost)]
use super::expression::texted::{cut_at, per_each, text_at};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{amount, is_blank, numbers_in, tidy, values_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, calls::texts::cut_ends};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::Kind;
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{each, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::pieces;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_known, lemma_plain_gives, lemma_tests_tell, lemma_text_worth, lemma_type_gives,
    one_meets, plain, tells, true_when, type_said, worth,
};
use crate::worked::{first_there, only_where};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};

verus! {

/// A value without the blanks around it, where it is a text.
pub(in crate::spl) open spec fn tidied() -> spec_fn(Value) -> Value {
    |x: Value|
        match x {
            Value::Str(t) => Value::Str(tidy(t)),
            _ => x,
        }
}

/// What an aggregate of numbers reads of a field of a kind.
pub(in crate::spl) open spec fn amounts_of(kind: Kind, v: Value) -> Value {
    match kind {
        Kind::Num | Kind::Time => v,
        Kind::Str => match v {
            Value::List(items) => Value::List(items.map_values(tidied())),
            _ => tidied()(v),
        },
        Kind::Text => over_each(v, tidied()),
    }
}

// ---- Blanks
/// The blanks are cut at both ends.
proof fn lemma_tidy(t: Text, of: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] of(c) == is_blank(c),
    ensures
        tidy(t) == trimmed_end(trimmed_start(t, of), of),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(of(t[0]) == is_blank(t[0]));
        assert(of(t.last()) == is_blank(t.last()));
        if is_blank(t[0]) {
            lemma_tidy(t.skip(1), of);
        } else if is_blank(t.last()) {
            let front = t.drop_last();
            assert(t.len() > 1);
            assert(front[0] == t[0]);
            lemma_tidy(front, of);
            assert(trimmed_start(front, of) == front);
        }
    }
}

/// So does the module.
proof fn lemma_cuts(s: Text)
    ensures
        cut_at(true, true, " \t\n\r"@)(s) == Value::Str(tidy(s)),
{
    reveal(cut_at);
    reveal_strlit(" \t\n\r");
    let chars = " \t\n\r"@;
    let of = |c: char| chars.contains(c);
    assert forall|c: char| #[trigger] of(c) == is_blank(c) by {
        assert(chars[0] == ' ' && chars[1] == '\t' && chars[2] == '\n' && chars[3] == '\r');
    }
    lemma_tidy(s, of);
    assert(cut_ends(true, true, chars, s) == trimmed_end(trimmed_start(s, of), of));
}

// ---- Texts
/// A text alone has the type of one.
proof fn lemma_text_named(v: Value)
    ensures
        (type_name(v) == "string"@) == (v is Str),
{
    reveal_strlit("missing");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    assert("string"@.len() == 6);
}

/// To be a text is to have its name.
proof fn lemma_text_met(e: Env, own: Map<Text, Text>, v: Value)
    ensures
        one_meets(e, own, means::Op::Eq, Case::Exact, type_said(v), seq![Value::Str("string"@)])
            == (v is Str),
{
    lemma_text_named(v);
    reveal_with_fuel(one, 2);
    let (said, values) = (type_said(v), seq![Value::Str("string"@)]);
    let p = plain(means::Op::Eq, Case::Exact);
    assert(listed(one(said)) =~= seq![said]);
    assert((compare(e, own, p, said, values[0]) is True) == (v is Str)) by {
        reveal(compare);
    }
    assert(listed(one(said))[0] == said);
    if v is Str {
        assert(compare(e, own, p, listed(one(said))[0], values[0]) is True);
    }
}

} // verus!

/// Whether a value is a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, v is Str),
)]
fn is_text(of: &Term) -> Predicate {
    let args = vec![of.again()];
    proof_decl! { let ghost given = args@; }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost said = kind; }
    let name = Term::text("string");
    let own = vec![name];
    proof_decl! { let ghost words = own@; }
    let r = test(kind, Op::Eq(None), own);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, v is Str) by {
            assert(given[0].formal() == of.formal());
            assert forall|x: means::Term| #[trigger] says_term(said.formal(), x) implies gives(w, x, at, type_said(v)) by {
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_known("type_of"@, each(given), f);
                assert(each(given)->List_0[0] == given[0].formal());
                assert(says_term(of.formal(), xs[0]));
                lemma_type_gives(w, xs, at, v);
            }
            assert(words[0] == name);
            lemma_text_worth(w, name, at, "string"@);
            let values = seq![Value::Str("string"@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, v is Str) by {
                lemma_tests_tell(w, p, said, Op::Eq(None), words, at, type_said(v), values);
                lemma_text_met(w.env, w.module.tokenizers, v);
            }
        }
    }
    r
}

/// One value without the blanks around it, where it is a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) ==> worth(w, r, at, tidied()(v)),
)]
fn one_amount(of: Term) -> Term {
    let (when, text) = (is_text(&of), of.again());
    proof_decl! { let ghost again = text; }
    let cut = without(text, " \t\n\r", true, true);
    let short = only_where(when, cut);
    let r = first_there(short, of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) implies worth(w, r, at, tidied()(v)) by {
            assert(worth(w, again, at, v));
            let u = per_each(true, v, cut_at(true, true, " \t\n\r"@));
            assert(worth(w, cut, at, u));
            assert(one_case(w, when, cut, at, v is Str, u));
            if let Value::Str(t) = v {
                lemma_cuts(t);
                assert(text_at(v) == t);
            }
            let first = if v is Str { u } else { Value::Missing };
            assert(two_worth(w, short, of, at, first, v));
        }
    }
    r
}

/// The values of a field as numbers are read of them.
#[verus_spec(r =>
    ensures
        forall|known: Column, w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v), is_held(known, v)]
            worth(w, of, at, v) && known.kind == kind && is_held(known, v) ==> worth(w, r, at, amounts_of(kind, v)),
)]
pub(super) fn amounts(of: Term, kind: Kind) -> Term {
    match kind {
        Kind::Num | Kind::Time => of,
        Kind::Str => {
            let r = without(of, " \t\n\r", true, true);
            proof! {
                assert forall|known: Column, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), is_held(known, v)]
                    worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, amounts_of(kind, v)) by {
                    lemma_held_text(known, v);
                    assert(worth(w, r, at, per_each(true, v, cut_at(true, true, " \t\n\r"@))));
                }
            }
            r
        }
        Kind::Text => {
            let it = Term::element("it");
            proof_decl! { let ghost element = it; }
            let make = one_amount(it);
            let r = mapped(of, "it", make);
            proof! {
                assert forall|known: Column, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), is_held(known, v)]
                    worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, amounts_of(kind, v)) by {
                    let f = tidied();
                    assert forall|i: int| 0 <= i < listed(v).len() implies worth(w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                        let x = listed(v)[i];
                        let there = at.element(0, "it"@, x);
                        assert(worth(w, element, there, x)) by {
                            assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(w, t, there, x) by {
                                lemma_plain_gives(w, t, there, x);
                            }
                        }
                        assert(!(x is List));
                    }
                    lemma_mapped_worth(w, r, of, "it"@, make, at, v, f);
                }
            }
            r
        }
    }
}

verus! {

/// What a text column holds is cut text by text.
proof fn lemma_held_text(known: Column, v: Value)
    requires
        known.kind is Str,
        is_held(known, v),
    ensures
        super::expression::texted::in_order(v),
        per_each(true, v, cut_at(true, true, " \t\n\r"@)) == amounts_of(Kind::Str, v),
{
    let f = cut_at(true, true, " \t\n\r"@);
    assert forall|i: int| 0 <= i < listed(v).len() && !(v is Missing) implies {
        let x = #[trigger] listed(v)[i];
        x is Str && f(text_at(x)) == tidied()(x)
    } by {
        let x = listed(v)[i];
        assert(meaning::is_of(known.kind, x));
        lemma_cuts(x->Str_0);
        assert(text_at(x) == x->Str_0);
    }
    if let Value::List(items) = v {
        assert(listed(v) == items);
        if items.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(!(items[0] is List));
            assert(one(v) == items[0]);
        }
        assert(items.map_values(|x: Value| f(text_at(x))) =~= items.map_values(tidied()));
    } else if !(v is Missing) {
        assert(listed(v)[0] == v);
    }
}

// ---- The numbers
/// A text without blanks around it has none.
proof fn lemma_tidy_again(t: Text)
    ensures
        tidy(tidy(t)) == tidy(t),
    decreases t.len(),
{
    if t.len() > 0 && is_blank(t[0]) {
        lemma_tidy_again(t.skip(1));
    } else if t.len() > 0 && is_blank(t.last()) {
        lemma_tidy_again(t.drop_last());
    }
}

/// One value is the number that the module reads of it.
proof fn lemma_one_amount(x: Value)
    requires
        !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration),
    ensures
        is_bare(tidied()(x)),
        amount(tidied()(x)) == amount(x),
        !opentide_semantics::number::clocked(one(tidied()(x))),
        !(tidied()(x) is Missing) && !(tidied()(x) is List),
{
    if let Value::Str(t) = x {
        lemma_tidy_again(t);
        lemma_finite(tidy(t));
    }
}

/// A number that a text writes is finite.
proof fn lemma_finite(t: Text)
    ensures
        meaning::terms::written_number(t) == opentide_semantics::text::read_number(t),
{
}

/// The same numbers are among values that are the same numbers.
proof fn lemma_numbers_kept(items: Seq<Value>, f: spec_fn(Value) -> Value)
    requires
        forall|i: int| 0 <= i < items.len() ==> amount(f(#[trigger] items[i])) == amount(items[i]),
    ensures
        numbers_in(items.map_values(f), false) == numbers_in(items, false),
    decreases items.len(),
{
    hide(amount);
    reveal(Seq::filter);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    let made = items.map_values(f);
    lemma_same_filter(items, has, |x: Value| amount(x) is Some);
    lemma_same_filter(made, has, |x: Value| amount(x) is Some);
    assert(numbers_in(items, false) =~= items.filter(has).map_values(of));
    assert(numbers_in(made, false) =~= made.filter(has).map_values(of));
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int| 0 <= i < front.len() implies amount(f(#[trigger] front[i])) == amount(
            front[i],
        ) by {
            assert(front[i] == items[i]);
        }
        lemma_numbers_kept(front, f);
        let before = front.map_values(f);
        assert(made.drop_last() =~= before);
        assert(made.last() == f(x));
        assert(amount(f(items[items.len() - 1])) == amount(x));
        lemma_same_filter(front, has, |x: Value| amount(x) is Some);
        lemma_same_filter(before, has, |x: Value| amount(x) is Some);
        assert(numbers_in(front, false) =~= front.filter(has).map_values(of));
        assert(numbers_in(before, false) =~= before.filter(has).map_values(of));
        if has(x) {
            assert(front.filter(has).push(x).map_values(of) =~= front.filter(has).map_values(
                of,
            ).push(of(x)));
            assert(before.filter(has).push(f(x)).map_values(of) =~= before.filter(has).map_values(
                of,
            ).push(of(x)));
        }
    } else {
        assert(made =~= items);
    }
}

/// What is read of a field that is no time are Splunk's numbers, each as the module reads it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_amounts(known: Column, v: Value)
    requires
        !(known.kind is Time),
        is_held(known, v),
    ensures
        ({
            let read = present(pieces(true, amounts_of(known.kind, v)));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& numbers_in(read, false) == numbers_in(values_of(v), false)
            &&& read.len() == values_of(v).len()
        }),
{
    hide(amount);
    hide(is_bare);
    hide(numbers_in);
    let there = |x: Value| !(x is Missing);
    let (f, items) = (tidied(), values_of(v));
    let read = pieces(true, amounts_of(known.kind, v));
    lemma_same_filter(read, there, |v: Value| !(v is Missing));
    if v is Missing {
        reveal_with_fuel(Seq::filter, 2);
        assert(read =~= seq![Value::Missing]);
        assert(seq![Value::Missing].drop_last() =~= Seq::empty());
        assert(present(read) =~= Seq::empty());
        assert(items =~= Seq::empty());
    } else {
        assert(items == listed(v));
        assert forall|i: int| 0 <= i < items.len() implies {
            let x = #[trigger] items[i];
            &&& !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration)
            &&& is_bare(f(x)) && amount(f(x)) == amount(x)
            &&& !opentide_semantics::number::clocked(one(f(x)))
            &&& !(f(x) is Missing) && !(f(x) is List)
            &&& known.kind is Num ==> f(x) == x
        } by {
            let x = items[i];
            assert(meaning::is_of(known.kind, x));
            if v is List {
                assert(!(v->List_0[i] is Duration));
            }
            lemma_one_amount(x);
        }
        let made = items.map_values(f);
        assert forall|i: int| 0 <= i < made.len() implies there(#[trigger] made[i]) by {
            assert(made[i] == f(items[i]));
        }
        lemma_all_kept(made, there);
        lemma_same_filter(made, there, |v: Value| !(v is Missing));
        assert(present(made) == made);
        assert(read =~= made) by {
            assert(listed(amounts_of(known.kind, v)) =~= made);
            assert forall|i: int| 0 <= i < made.len() implies one(#[trigger] made[i])
                == made[i] by {
                assert(made[i] == f(items[i]));
            }
        }
        assert(present(read) == made);
        lemma_numbers_kept(items, f);
        assert forall|i: int| 0 <= i < made.len() implies is_bare(#[trigger] made[i])
            && !opentide_semantics::number::clocked(one(made[i])) by {
            assert(made[i] == f(items[i]));
        }
    }
}

} // verus!
