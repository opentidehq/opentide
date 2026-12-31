//! The functions of arrays that are more than one row: `arrays.length` and
//! `arrays.join_string`, made of the terms of their arguments ([`super::listed`]).
//!
//! What is proved: each term is worth what the meaning gives, of a list of texts for
//! `arrays.join_string`. For later (#5246): `arrays.length` of a path through several
//! repeated fields, and `arrays.min`, which the module gives as the whole number or the
//! text that it is and the meaning as a FLOAT.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::coded::{lemma_same_worth, terms_of};
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{elements, item};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{join, text_of, text_or};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, how_many, lemma_call_worth, lemma_has_text};
use crate::called::{plain_call, size};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::filled::single::{all_alike, reads_alike};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, worth};

verus! {

/// Whether a function is made here.
pub(super) open spec fn is_made(name: Text) -> bool {
    name == "arrays.length"@ || name == "arrays.join_string"@
}

/// What one of them gives of its arguments.
pub(super) open spec fn lists_give(name: Text, args: Seq<Value>) -> Value {
    if name == "arrays.length"@ {
        Value::Int(elements(item(args, 0)).len() as int)
    } else {
        join(args)
    }
}

/// Whether some values have a text each.
pub(super) open spec fn have_texts(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> as_text(#[trigger] items[i]) is Some
}

/// Whether a function is asked of what its page speaks of: `arrays.join_string` of an
/// array of texts, which a number is too, and of a text to put between them. No list is
/// as long as a number of 64 bits.
pub(super) open spec fn takes_these(name: Text, args: Seq<Value>) -> bool {
    if name == "arrays.length"@ {
        args.len() == 1 && fits(elements(args[0]).len() as int)
    } else {
        1 <= args.len() <= 2 && !(args[0] is Missing) && have_texts(listed(args[0])) && (args.len()
            == 2 ==> as_text(args[1]) is Some)
    }
}

/// The function gives the same of a list of one value and of that value.
pub(super) proof fn lemma_gives_alike(name: Text, read: Seq<Value>, said: Seq<Value>)
    requires
        is_made(name),
        all_alike(1, false, read, said),
        takes_these(name, said),
    ensures
        lists_give(name, read) == lists_give(name, said),
        takes_these(name, read),
{
    assert(reads_alike(false, read[0], said[0]));
    if said.len() == 2 {
        assert(read[1] == said[1]);
    }
}

/// None of some values is left out where all are kept.
proof fn lemma_all_kept(items: Seq<Value>, keep: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < items.len() ==> keep(#[trigger] items[i]),
    ensures
        items.filter(keep) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        assert(keep(items[items.len() - 1]));
        lemma_all_kept(items.drop_last(), keep);
        assert(items.drop_last().push(items.last()) =~= items);
    } else {
        assert(items.filter(keep) =~= items);
    }
}

/// The texts of some values.
proof fn lemma_their_texts(items: Seq<Value>)
    requires
        have_texts(items),
    ensures
        all_texts(items) == Some(items.map_values(|v: Value| text_of(v))),
    decreases items.len(),
{
    let of = |v: Value| text_of(v);
    if items.len() > 0 {
        assert forall|i: int| 0 <= i < items.len() - 1 implies as_text(
            #[trigger] items.drop_last()[i],
        ) is Some by {
            assert(items.drop_last()[i] == items[i]);
        }
        lemma_their_texts(items.drop_last());
        assert(as_text(items[items.len() - 1]) is Some);
        assert(items.map_values(of) =~= items.drop_last().map_values(of).push(of(items.last())));
    } else {
        assert(items.map_values(of) =~= Seq::empty());
    }
}

/// `join` of a list of texts.
#[verifier::spinoff_prover]
proof fn lemma_joins(e: Env, args: Seq<Value>, by: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        takes_these("arrays.join_string"@, args),
        as_text(by) == Some(text_or(args, 1, Seq::empty())),
    ensures
        call(e, means::Function::Join, seq![args[0], by], false, inner) == Ok::<Value, Stop>(
            join(args),
        ),
{
    reveal_strlit("arrays.join_string");
    reveal_strlit("arrays.length");
    assert("arrays.join_string"@.len() != "arrays.length"@.len());
    let given = seq![args[0], by];
    let items = listed(args[0]);
    let keep = |v: Value| !(v is Missing);
    assert forall|i: int| 0 <= i < items.len() implies keep(#[trigger] items[i]) by {
        assert(as_text(items[i]) is Some);
    }
    lemma_all_kept(items, keep);
    lemma_their_texts(items);
    assert(elements(item(args, 0)) == items);
    assert(!some_missing(given)) by {
        assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is Missing) by {}
    }
    reveal(call);
    reveal(function);
    assert(given[0] == args[0] && given[1] == by);
}

} // verus!
/// `list` of some values that are there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, items@, at, values)
            && (forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is Missing)) ==> worth(w, r, at, Value::List(values)),
)]
pub(super) fn list_of(items: Vec<Term>) -> Term {
    proof_decl! { let ghost given = items@; }
    proof! {
        reveal_strlit("list");
        reveal_strlit("split");
        reveal_strlit("join");
        reveal_strlit("size");
        assert("list"@[0] == 'l' && "split"@[0] == 's' && "join"@[0] == 'j' && "size"@[0] == 's');
    }
    let r = plain_call("list", items);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, at, values)
            && (forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is Missing)) implies worth(w, r, at, Value::List(values)) by {
            let v = Value::List(values);
            let keep = |v: Value| !(v is Missing);
            lemma_all_kept(values, keep);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::List, values, false, inner) == Ok::<Value, Stop>(v) by {
                reveal(call);
            }
            assert(comes_out(w.env, means::Function::List, values, v));
            lemma_call_worth(w, r, means::Function::List, given, at, values, v);
        }
    }
    r
}

/// The number 0, at its place.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(0)),
)]
fn none(place: ByteSpan) -> Term {
    let bare = Term::constant(Constant::Int(0));
    proof_decl! { let ghost of = bare; }
    let r = bare.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(0)) by {
            lemma_constant_worth(w, Constant::Int(0), of, at);
            lemma_placed_worth(w, r, of, at, Value::Int(0));
        }
    }
    r
}

/// `arrays.length`: how many elements a list has, and 0 where there is none. `all` where
/// the term is the column of a list, which is there.
#[verus_spec(r =>
    requires
        given@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, args: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, args)
            && takes_these("arrays.length"@, args) && (all ==> !(args[0] is Missing))
            ==> worth(w, r, at, lists_give("arrays.length"@, args)),
)]
pub(super) fn length(given: &[Given], all: bool, place: ByteSpan) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let bare = size(of);
    proof_decl! { let ghost sized = bare; }
    let count = bare.at(place, &[]);
    proof_decl! { let ghost counted = count; }
    proof! {
        assert forall|w: World, at: Scope, args: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, args)
            && args.len() > 0 implies worth(w, counted, at, how_many(args[0])) by {
            assert(terms_of(given@)[0] == given@[0].term);
            lemma_same_worth(w, given@[0].term, value, at, args[0]);
            lemma_placed_worth(w, counted, sized, at, how_many(args[0]));
        }
    }
    if all {
        return count;
    }
    let zero = none(place);
    proof_decl! { let ghost nothing = zero; }
    let bare = or_else(count, zero);
    proof_decl! { let ghost found = bare; }
    let r = bare.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope, args: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, args)
            && takes_these("arrays.length"@, args) implies worth(w, r, at, lists_give("arrays.length"@, args)) by {
            assert(worth(w, counted, at, how_many(args[0])));
            assert(worth(w, nothing, at, Value::Int(0)));
            lemma_placed_worth(w, r, found, at, lists_give("arrays.length"@, args));
        }
    }
    r
}

/// `arrays.join_string`: the elements of a list with a text between them.
#[verus_spec(r =>
    requires
        1 <= given@.len() <= 2,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, args: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, args)
            && takes_these("arrays.join_string"@, args) ==> worth(w, r, at, lists_give("arrays.join_string"@, args)),
)]
pub(super) fn join_all(given: &[Given], place: ByteSpan) -> Term {
    let of = given[0].term.again();
    let by = if given.len() > 1 {
        given[1].term.again()
    } else {
        let bare = Term::text("");
        proof_decl! { let ghost text = bare; }
        let r = bare.at(place, &[]);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(Seq::empty())) by {
                lemma_text_worth(w, text, at, Seq::empty());
                lemma_placed_worth(w, r, text, at, Value::Str(Seq::empty()));
            }
        }
        r
    };
    proof_decl! { let ghost (list, between) = (of, by); }
    let args = vec![of, by];
    proof! {
        assert(args@ =~= seq![list, between]);
        reveal_strlit("join");
        reveal_strlit("split");
        reveal_strlit("arrays.join_string");
        reveal_strlit("arrays.length");
        assert("join"@[0] == 'j' && "split"@[0] == 's');
        assert("arrays.join_string"@.len() != "arrays.length"@.len());
    }
    let bare = plain_call("join", args);
    proof_decl! { let ghost made = bare; }
    let r = bare.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope, args: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, args)
            && takes_these("arrays.join_string"@, args) implies worth(w, r, at, lists_give("arrays.join_string"@, args)) by {
            assert(terms_of(given@)[0] == given@[0].term);
            lemma_same_worth(w, given@[0].term, list, at, args[0]);
            let b = if args.len() > 1 { args[1] } else { Value::Str(Seq::empty()) };
            if args.len() > 1 {
                assert(terms_of(given@)[1] == given@[1].term);
                lemma_same_worth(w, given@[1].term, between, at, args[1]);
                lemma_has_text(args[1]);
            }
            assert(worth(w, between, at, b));
            let own = seq![args[0], b];
            let v = join(args);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::Join, own, false, inner) == Ok::<Value, Stop>(v) by {
                lemma_joins(w.env, args, b, inner);
            }
            assert(comes_out(w.env, means::Function::Join, own, v));
            let terms = seq![list, between];
            assert forall|i: int| 0 <= i < terms.len() implies worth(w, #[trigger] terms[i], at, own[i]) by {}
            lemma_call_worth(w, made, means::Function::Join, terms, at, own, v);
            lemma_placed_worth(w, r, made, at, v);
        }
    }
    r
}
