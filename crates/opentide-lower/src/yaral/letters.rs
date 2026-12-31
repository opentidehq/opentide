//! `strings.split` by an empty text: each character of a text.
//!
//! What is proved: of a text, the term is worth what `meaning::functions` says.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::anchors::{entries, lemma_unquoted_head, no_met};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, captured, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Found, State, Tree, Want, all_matches, and_then, each as each_of, first_of, fresh, from_here,
    matches_from, outcomes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Met, Quoted, alternatives_is, at, flags, item, part_is, passed, repeated, row_is, sign,
    starts_flags, then_is, unquoted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, match_of, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::coded::{lemma_same_worth, terms_of};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{argument, split_text, text_of, text_or};
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again,
    lemma_option, made_call,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, dressed, each, plainly, put_in, says_term};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::worth;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Any character, as the reader reads `(?s).`.
spec fn any_one() -> Tree {
    Tree::Row(Box::new(Tree::One(Seq::empty(), true)), Box::new(Tree::Empty))
}

/// The function that gives each character.
spec fn takes_each() -> means::Function {
    means::Function::Capture {
        pattern: "(?s)."@,
        dialect: means::Choice::Set(Dialect::Re2),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(0)),
        no_match: means::Choice::Set(NoMatch::Empty),
        all: means::Choice::Set(true),
        max: None,
    }
}

/// `(?s).` is any character, a line's end too.
#[verifier::spinoff_prover]
proof fn lemma_any_read()
    ensures
        read_pattern(Dialect::Re2, "(?s)."@, Seq::empty(), Case::Exact, Asks::Groups) matches Some(
            of,
        ) && of.tree == any_one() && of.groups == 0,
{
    reveal(read_pattern);
    reveal_strlit("(?s).");
    let d = Dialect::Re2;
    let p = "(?s)."@;
    assert(p =~= seq!['(', '?', 's', ')', '.']);
    let f = Flags { case: Case::Exact, dot: false, lines: false, spaced: false, swapped: false };
    let g = Flags { dot: true, ..f };
    assert(p + Seq::empty() =~= p);
    assert forall|i: int| 0 <= i < p.len() implies p[i] != '\\' by {}
    lemma_unquoted_head(d, p, Seq::empty());
    let q = entries(p);
    assert(q + Seq::empty() =~= q);
    assert(unquoted(d, p, false) == Some(q));
    let met = no_met();
    assert(at(q, 0) == Some('('));
    assert(at(q, 1) == Some('?'));
    assert(at(q, 2) == Some('s'));
    assert(at(q, 3) == Some(')'));
    assert(at(q, 4) == Some('.'));
    assert(at(q, 5) is None);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(starts_flags(q, 0));
    assert(flags(d, q, 3, g, true, true) == Some((g, 3nat)));
    assert(flags(d, q, 2, f, true, false) == Some((g, 3nat)));
    row_is(d, q, 4, g, met, true);
    assert(passed(d, q, 4, g) == Some(4nat));
    assert(!starts_flags(q, 4));
    part_is(d, q, 4, g, met);
    let one = Tree::One(Seq::empty(), true);
    assert(item(d, q, 4, g, met) == Some((one, 5nat, met)));
    then_is(d, q, 5, g, met, one);
    assert(passed(d, q, 5, g) == Some(5nat));
    assert(sign(q, 5) is None);
    assert(repeated(d, q, 5, g, one) == Some((one, 5nat)));
    row_is(d, q, 5, g, met, false);
    reveal_with_fuel(opentide_semantics::perl::keeping, 3);
    reveal_with_fuel(opentide_semantics::perl::agreed, 3);
}

/// Any character is the one that stands there.
proof fn lemma_here(s: Text, at: nat, want: Want)
    requires
        at < s.len(),
        want is Any,
    ensures
        from_here(any_one(), s, 0, at, want) == Some(fresh(at + 1, 0)),
{
    let st = fresh(at, 0);
    let one = Tree::One(Seq::empty(), true);
    let next = State { at: at + 1, groups: st.groups };
    assert(next.groups =~= fresh(at + 1, 0).groups);
    assert(outcomes(one, s, st) =~= seq![next]);
    assert(outcomes(Tree::Empty, s, next) =~= seq![next]);
    let then = and_then(Tree::Empty, s);
    assert(then(next) == seq![next]);
    assert(seq![next].skip(1) =~= Seq::<State>::empty());
    assert(each_of(seq![next].skip(1), then) =~= Seq::<State>::empty());
    assert(each_of(seq![next], then) =~= seq![next]);
    assert(outcomes(any_one(), s, st) == each_of(outcomes(one, s, st), then));
}

/// And there is none at the end of the text.
proof fn lemma_at_end(s: Text, last: Option<nat>)
    ensures
        matches_from(Dialect::Re2, any_one(), s, 0, s.len(), last) =~= Seq::<Found>::empty(),
{
    let st = fresh(s.len(), 0);
    let one = Tree::One(Seq::empty(), true);
    assert(outcomes(one, s, st) =~= Seq::<State>::empty());
    assert(outcomes(any_one(), s, st) == each_of(outcomes(one, s, st), and_then(Tree::Empty, s)));
    assert(from_here(any_one(), s, 0, s.len(), Want::Any) is None);
    assert(matches_from(Dialect::Re2, any_one(), s, 0, s.len() + 1, last) =~= Seq::<
        Found,
    >::empty());
}

/// The matches from a place on are the characters from there.
proof fn lemma_each_found(s: Text, at: nat, last: Option<nat>)
    requires
        at <= s.len(),
    ensures
        matches_from(Dialect::Re2, any_one(), s, 0, at, last) =~= Seq::new(
            (s.len() - at) as nat,
            |i: int| Found { start: (at + i) as nat, end: fresh((at + i + 1) as nat, 0) },
        ),
    decreases s.len() - at,
{
    if at == s.len() {
        lemma_at_end(s, last);
    } else {
        lemma_here(s, at, Want::Any);
        lemma_each_found(s, at + 1, Some(at + 1));
    }
}

/// The whole texts of matches, each a character.
proof fn lemma_all_captured(s: Text, found: Seq<opentide_semantics::text::Match>)
    requires
        found.len() <= s.len(),
        forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).groups.len() == 1 && found[i].groups[0]
                == Some(seq![s[i]]),
    ensures
        captured(found, CaptureGroup::Number(0)) =~= Seq::new(
            found.len(),
            |i: int| Value::Str(seq![s[i]]),
        ),
    decreases found.len(),
{
    if found.len() > 0 {
        let before = found.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies (#[trigger] before[i]).groups.len() == 1
            && before[i].groups[0] == Some(seq![s[i]]) by {
            assert(before[i] == found[i]);
        }
        lemma_all_captured(s, before);
        assert(found.last() == found[found.len() - 1]);
    }
}

/// What the function gives of a text.
#[verifier::spinoff_prover]
proof fn lemma_gives_each(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        one(v) is Str,
    ensures
        call(e, takes_each(), seq![v], false, inner) == Ok::<Value, Stop>(
            Value::List(Seq::new(one(v)->Str_0.len(), |i: int| Value::Str(seq![one(v)->Str_0[i]]))),
        ),
{
    let s = one(v)->Str_0;
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    reveal(call);
    reveal(function);
    reveal(regex_matches);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    assert(as_text(own[0]) == Some(s));
    lemma_any_read();
    let of = read_pattern(Dialect::Re2, "(?s)."@, Seq::empty(), Case::Exact, Asks::Groups)->0;
    lemma_each_found(s, 0, None);
    let places = all_matches(Dialect::Re2, of.tree, s, 0, false);
    let found = regex_matches(
        Dialect::Re2,
        "(?s)."@,
        Seq::empty(),
        Case::Exact,
        Asks::Groups,
        s,
    )->0;
    assert(found.len() == s.len());
    assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).groups.len() == 1
        && found[i].groups[0] == Some(seq![s[i]]) by {
        assert(found[i] == match_of(s, places[i], of.names));
        assert(s.subrange(i, i + 1) =~= seq![s[i]]);
    }
    lemma_all_captured(s, found);
}

/// The call that is made is that function's.
#[verifier::spinoff_prover]
proof fn lemma_made_each(
    first: Term,
    m0: Term,
    m1: Term,
    m2: Term,
    m3: Term,
    m4: Term,
    r: Term,
    args: Seq<Term>,
)
    requires
        dressed(first.formal(), call_json("capture"@, each(args))),
        put_in(first.formal(), "pattern"@, formal::Json::Str("(?s)."@), m0.formal()),
        put_in(m0.formal(), "dialect"@, Dialect::Re2.formal(), m1.formal()),
        put_in(m1.formal(), "case"@, Case::Exact.formal(), m2.formal()),
        put_in(m2.formal(), "group"@, formal::Json::Int(0), m3.formal()),
        put_in(m3.formal(), "all"@, formal::Json::Bool(true), m4.formal()),
        put_in(m4.formal(), "no_match"@, formal::Json::Str("empty"@), r.formal()),
    ensures
        made_call(r, takes_each(), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "flags" "group" "no_match" "all" "max" "call" "args" "lists" "field" "const" "open" "missing" "empty"];
    Dialect::Re2.lemma_reads();
    Case::Exact.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    assert("missing"@.len() != "empty"@.len());
    lemma_word(NoMatch::Empty, formal::Json::Str("empty"@));
    let of = each(args);
    let name = "capture"@;
    lemma_calls(name, of);
    letters!["at" "via" "written"];
    let whole = call_json(name, of);
    assert(crate::called::calls(first.formal(), name, of));
    assert(get(whole, "flags"@) is None && get(whole, "max"@) is None);
    assert(get(first.formal(), "flags"@) is None && get(first.formal(), "max"@) is None);
    lemma_option(first.formal(), name, of, "pattern"@, formal::Json::Str("(?s)."@), m0.formal());
    lemma_option(m0.formal(), name, of, "dialect"@, Dialect::Re2.formal(), m1.formal());
    lemma_option(m1.formal(), name, of, "case"@, Case::Exact.formal(), m2.formal());
    lemma_option(m2.formal(), name, of, "group"@, formal::Json::Int(0), m3.formal());
    lemma_option(m3.formal(), name, of, "all"@, formal::Json::Bool(true), m4.formal());
    lemma_option(m4.formal(), name, of, "no_match"@, formal::Json::Str("empty"@), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == takes_each() && crate::made::terms_say(
        of,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), name, of, x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

} // verus!

/// `strings.split` by an empty text: a list of the text's characters.
#[verus_spec(r =>
    requires
        given@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && argument(values, 0) is Str && text_or(values, 1, seq![',']).len() == 0
            ==> worth(w, r, at, split_text(values)),
)]
pub(super) fn each_letter(given: &[Given], place: ByteSpan) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let args = vec![of];
    proof! {
        assert(args@ =~= seq![value]);
        letters!["capture" "pattern" "dialect" "case" "group" "all" "no_match" "call" "args"];
    }
    let bare = Term::call("capture", args);
    let made = bare.at(place, &[]);
    proof_decl! { let ghost first = made; }
    let made = made.with("pattern", "(?s).");
    proof_decl! { let ghost m0 = made; }
    let made = made.with("dialect", Dialect::Re2);
    proof_decl! { let ghost m1 = made; }
    let made = made.with("case", Case::Exact);
    proof_decl! { let ghost m2 = made; }
    let made = made.with("group", 0u32);
    proof_decl! { let ghost m3 = made; }
    let made = made.with("all", true);
    proof_decl! { let ghost m4 = made; }
    let r = made.with("no_match", "empty");
    proof! {
        lemma_made_each(first, m0, m1, m2, m3, m4, r, seq![value]);
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && argument(values, 0) is Str && text_or(values, 1, seq![',']).len() == 0
            implies worth(w, r, at, split_text(values)) by {
            let v = values[0];
            lemma_one_again(v);
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, v));
            lemma_same_worth(w, given@[0].term, value, at, v);
            let s = one(v)->Str_0;
            assert(text_of(one(v)) == s);
            let had = Value::List(Seq::new(s.len(), |i: int| Value::Str(seq![s[i]])));
            assert(split_text(values)->List_0 =~= had->List_0);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, takes_each(), seq![v], false, inner) == Ok::<Value, Stop>(had) by {
                lemma_gives_each(w.env, v, inner);
            }
            assert(comes_out(w.env, takes_each(), seq![v], had));
            lemma_call_worth(w, r, takes_each(), seq![value], at, seq![v], had);
        }
    }
    r
}
