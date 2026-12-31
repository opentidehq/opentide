//! `re.capture`, `re.capture_all` and `re.replace`: what a regular expression finds in a
//! text, and the text with other text for it.
//!
//! What is proved: each term is worth what `meaning::functions` says of a value that is a
//! text or, of the first two, nothing or several; of `re.capture_all` where the pattern's
//! group holds in each match ([`each_holds`]).
use opentide_mir::pattern_groups;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    at_most, call, captured, function, group_of, group_text, rewritten, some_list, some_missing,
};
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
use opentide_semantics::pattern::{Found, Tree, Want, first_in, fresh, matches_from, outcomes_in};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Match, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::coded::{lemma_same_worth, terms_of};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, capture, captured_text, matches_of, names_groups, replace, replaces, template,
};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again,
    lemma_option, made_call,
};
use crate::exabeam::glyphs::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What the evaluator says of how many groups a pattern has.
pub(super) uninterp spec fn mir_groups(pattern: Text, every: bool) -> Option<usize>;

/// What is asked of a pattern.
pub(super) open spec fn asked_of(every: bool) -> Asks {
    if every {
        Asks::Groups
    } else {
        Asks::First
    }
}

/// Whether the group of a pattern that has one holds a text in each match: one that no
/// match reaches (`a(b)?`) is no element of what the module gives, and `""` in what the
/// vendor does.
pub(super) open spec fn each_holds(pattern: Text, v: Value) -> bool {
    matches_of(pattern, v, Asks::Groups) matches Some(found) ==> forall|i: int|
        0 <= i < found.len() && found[i].groups.len() >= 2 ==> (
        #[trigger] found[i]).groups[1] is Some
}

/// Whether a value is a text, or has none.
pub(super) open spec fn text_or_none(v: Value) -> bool {
    one(v) is Str || one(v) is Missing || one(v) is List
}

} // verus!

/// How many groups a pattern has, of one that is read. Trusted, since
/// `opentide_mir::pattern_groups` says only what an answer means, for it has none where
/// its budget ends: this names its answer.
// unproved(library): `pattern_groups` has none where its budget ends, which its contract does not say
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == mir_groups(pattern@, every),
        r matches Some(many) ==> (read_pattern(Dialect::Re2, pattern@, Seq::empty(), Case::Exact, asked_of(every)) matches Some(of)
            && of.groups == many),
)]
pub(super) fn groups_in(pattern: &str, every: bool) -> Option<usize> {
    let asks = if every { Asks::Groups } else { Asks::First };
    pattern_groups(Dialect::Re2, pattern, "", Case::Exact, asks)
}

verus! {

/// The function that `re.capture` is.
spec fn takes(pattern: Text, group: nat, every: bool) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Re2),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(every),
        max: None,
    }
}

/// Whether each match has as many groups.
spec fn have_groups(found: Seq<Found>, groups: nat) -> bool {
    forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]).end.groups.len() == groups
}

/// Each match of a pattern has its groups.
#[verifier::spinoff_prover]
proof fn lemma_grouped(dialect: Dialect, t: Tree, s: Text, groups: nat, at: nat, last: Option<nat>)
    ensures
        have_groups(matches_from(dialect, t, s, groups, at, last), groups),
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        let of = opentide_semantics::pattern::outcomes(t, s, fresh(at, groups));
        outcomes_in(t, s, fresh(at, groups), groups);
        first_in(of, Want::Any, s, at, groups);
        first_in(of, Want::Past(at), s, at, groups);
        let any = opentide_semantics::pattern::from_here(t, s, groups, at, Want::Any);
        let past = opentide_semantics::pattern::from_here(t, s, groups, at, Want::Past(at));
        assert(any matches Some(x) ==> x.groups.len() == groups);
        assert(past matches Some(y) ==> y.groups.len() == groups);
        if let Some(x) = any {
            if at < x.at && x.at <= s.len() {
                lemma_grouped(dialect, t, s, groups, x.at, Some(x.at));
            }
        }
        if let Some(y) = past {
            if at < y.at && y.at <= s.len() {
                lemma_grouped(dialect, t, s, groups, y.at, Some(y.at));
            }
        }
        lemma_grouped(dialect, t, s, groups, at + 1, Some(at));
        lemma_grouped(dialect, t, s, groups, at + 1, last);
    }
}

/// The matches that are found have the whole match and each group of the pattern.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_found(pattern: Text, every: bool, s: Text)
    ensures
        read_pattern(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asked_of(every),
        ) matches Some(of) ==> (regex_matches(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asked_of(every),
            s,
        ) matches Some(found) && forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).groups.len() == of.groups + 1
                && found[i].groups[0] is Some),
{
    reveal(regex_matches);
    if let Some(of) = read_pattern(
        Dialect::Re2,
        pattern,
        Seq::empty(),
        Case::Exact,
        asked_of(every),
    ) {
        lemma_grouped(Dialect::Re2, of.tree, s, of.groups, 0, None);
    }
}

/// The groups of each match are the texts that the meaning takes of it.
pub(super) proof fn lemma_captured(found: Seq<Match>, group: nat)
    requires
        group <= 1,
        forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).groups.len() == group + 1
                && found[i].groups[group as int] is Some,
    ensures
        captured(found, CaptureGroup::Number(group)) =~= Seq::new(
            found.len(),
            |i: int| Value::Str(captured_text(found[i])),
        ),
    decreases found.len(),
{
    if found.len() > 0 {
        let before = found.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies (#[trigger] before[i]).groups.len()
            == group + 1 && before[i].groups[group as int] is Some by {
            assert(before[i] == found[i]);
        }
        lemma_captured(before, group);
        assert(found.last() == found[found.len() - 1]);
        assert(found.last().groups[group as int] is Some);
    }
}

/// What `capture` gives of a text.
#[verifier::spinoff_prover]
proof fn lemma_function_captures(
    e: Env,
    pattern: Text,
    group: nat,
    every: bool,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args[0] is Str,
    ensures
        function(e, takes(pattern, group, every), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Re2,
                pattern,
                Seq::empty(),
                Case::Exact,
                asked_of(every),
                args[0]->Str_0,
            ) {
                None => Value::Missing,
                Some(found) => if every {
                    if captured(found, CaptureGroup::Number(group)).len() == 0 {
                        Value::Missing
                    } else {
                        Value::List(captured(found, CaptureGroup::Number(group)))
                    }
                } else if found.len() == 0 {
                    Value::Missing
                } else {
                    match group_of(found[0], CaptureGroup::Number(group)) {
                        Some(s) => Value::Str(s),
                        None => Value::Missing,
                    }
                },
            },
        ),
{
    reveal(function);
    assert(as_text(args[0]) == Some(args[0]->Str_0));
}

/// A value, or an empty text or list where it is missing.
spec fn filled_in(v: Value, every: bool) -> Value {
    if !(v is Missing) {
        v
    } else if every {
        Value::List(Seq::empty())
    } else {
        Value::Str(Seq::empty())
    }
}

/// What the call of `capture` gives.
spec fn captures(pattern: Text, group: nat, every: bool, v: Value) -> Value {
    match one(v) {
        Value::Str(s) => match regex_matches(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asked_of(every),
            s,
        ) {
            None => Value::Missing,
            Some(found) => if every {
                if captured(found, CaptureGroup::Number(group)).len() == 0 {
                    Value::Missing
                } else {
                    Value::List(captured(found, CaptureGroup::Number(group)))
                }
            } else if found.len() == 0 {
                Value::Missing
            } else {
                match group_of(found[0], CaptureGroup::Number(group)) {
                    Some(s) => Value::Str(s),
                    None => Value::Missing,
                }
            },
        },
        _ => Value::Missing,
    }
}

/// What the call gives, and an empty text or list where it is missing, is what the
/// meaning says.
#[verifier::spinoff_prover]
proof fn lemma_captures(
    e: Env,
    pattern: Text,
    group: nat,
    every: bool,
    v: Value,
    unknown: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        group <= 1,
        read_pattern(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asked_of(every),
        ) matches Some(of) && of.groups == group,
        text_or_none(v),
        every ==> each_holds(pattern, v),
    ensures
        call(e, takes(pattern, group, every), seq![v], false, inner) == Ok::<Value, Stop>(
            captures(pattern, group, every, v),
        ),
        filled_in(captures(pattern, group, every, v), every) == capture(v, pattern, every, unknown),
{
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    reveal(call);
    if one(v) is Str {
        let s = one(v)->Str_0;
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        lemma_function_captures(e, pattern, group, every, own, inner);
        lemma_found(pattern, every, s);
        let found = regex_matches(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asked_of(every),
            s,
        )->0;
        if every {
            assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).groups.len()
                == group + 1 && found[i].groups[group as int] is Some by {}
            assert(matches_of(pattern, v, Asks::Groups) == Some(found));
            lemma_captured(found, group);
            assert(capture(v, pattern, every, unknown)->List_0 =~= captured(
                found,
                CaptureGroup::Number(group),
            ));
            if found.len() == 0 {
                assert(captured(found, CaptureGroup::Number(group)) =~= Seq::empty());
            }
        }
    } else {
        if every {
            assert(capture(v, pattern, every, unknown)->List_0 =~= Seq::empty());
        }
        if one(v) is Missing {
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            assert(own[0] is List);
            assert(some_list(own, 0));
        }
    }
}

/// A call with a pattern, a group and maybe `all` is `capture` with them.
#[verifier::spinoff_prover]
proof fn lemma_made_capture(
    first: Term,
    m0: Term,
    m1: Term,
    m2: Term,
    m3: Term,
    r: Term,
    args: Seq<Term>,
    pattern: Text,
    group: nat,
    every: bool,
)
    requires
        first.formal() == call_json("capture"@, each(args)),
        put_in(first.formal(), "pattern"@, formal::Json::Str(pattern), m0.formal()),
        put_in(m0.formal(), "dialect"@, Dialect::Re2.formal(), m1.formal()),
        put_in(m1.formal(), "case"@, Case::Exact.formal(), m2.formal()),
        put_in(m2.formal(), "group"@, formal::Json::Int(group as int), m3.formal()),
        if every {
            put_in(m3.formal(), "all"@, formal::Json::Bool(true), r.formal())
        } else {
            r == m3
        },
    ensures
        made_call(r, takes(pattern, group, every), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "flags" "group" "no_match" "all" "max" "call" "args" "lists" "field" "const" "open"];
    Dialect::Re2.lemma_reads();
    Case::Exact.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    let of = each(args);
    lemma_calls("capture"@, of);
    lemma_option(
        first.formal(),
        "capture"@,
        of,
        "pattern"@,
        formal::Json::Str(pattern),
        m0.formal(),
    );
    lemma_option(m0.formal(), "capture"@, of, "dialect"@, Dialect::Re2.formal(), m1.formal());
    lemma_option(m1.formal(), "capture"@, of, "case"@, Case::Exact.formal(), m2.formal());
    lemma_option(
        m2.formal(),
        "capture"@,
        of,
        "group"@,
        formal::Json::Int(group as int),
        m3.formal(),
    );
    if every {
        lemma_option(m3.formal(), "capture"@, of, "all"@, formal::Json::Bool(true), r.formal());
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == takes(pattern, group, every)
        && crate::made::terms_say(of, xs)) by {
        let deep = lemma_called(r.formal(), "capture"@, of, x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

/// An empty list.
pub(super) proof fn lemma_nothing(w: World, r: Term, at: Scope)
    requires
        made_call(r, means::Function::List, Seq::empty()),
    ensures
        worth(w, r, at, Value::List(Seq::empty())),
{
    reveal(call);
    assert(opentide_semantics::function::present(Seq::<Value>::empty()) =~= Seq::<Value>::empty());
    assert(comes_out(w.env, means::Function::List, Seq::empty(), Value::List(Seq::empty())));
    lemma_call_worth(
        w,
        r,
        means::Function::List,
        Seq::empty(),
        at,
        Seq::empty(),
        Value::List(Seq::empty()),
    );
}

} // verus!

/// What a pattern finds first in a text, or each time: its group where it has one, else
/// the whole match. `""` or an empty list where it finds nothing.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        pattern@.len() > 0,
        group <= 1,
        read_pattern(Dialect::Re2, pattern@, Seq::empty(), Case::Exact, asked_of(every)) matches Some(of)
            && of.groups == group,
    ensures
        plainly(r.formal()),
        open is None ==> forall|w: World, at: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), at, values), capture(argument(values, 0), pattern@, every, unknown)]
            all_worth(w, terms_of(given@), at, values) && text_or_none(values[0]) && (every ==> each_holds(
                pattern@,
                values[0],
            )) ==> worth(w, r, at, capture(argument(values, 0), pattern@, every, unknown)),
)]
pub(super) fn found(
    given: &[Given],
    pattern: &str,
    group: u32,
    every: bool,
    open: Option<Choice<Case>>,
) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let args = vec![of];
    proof! {
        assert(args@ =~= seq![value]);
        letters!["capture" "pattern" "dialect" "case" "group" "all" "call" "args" "list"];
    }
    let made = Term::call("capture", args);
    proof_decl! { let ghost first = made; }
    let made = made.with("pattern", pattern);
    proof_decl! { let ghost m0 = made; }
    let made = made.with("dialect", Dialect::Re2);
    proof_decl! { let ghost m1 = made; }
    proof_decl! { let ghost kept = open is None; }
    let made = match open {
        None => made.with("case", Case::Exact),
        Some(case) => made.with("case", case),
    };
    proof_decl! { let ghost m2 = made; }
    let made = made.with("group", group);
    proof_decl! { let ghost m3 = made; }
    let made = if every { made.with("all", true) } else { made };
    proof_decl! { let ghost called = made; }
    let none = if every {
        plain_call("list", Vec::new())
    } else {
        Term::text("")
    };
    proof_decl! { let ghost nothing = none; }
    let r = or_else(made, none);
    proof! {
        letters![""];
        assert(""@ =~= Seq::<char>::empty());
        if kept {
        lemma_made_capture(first, m0, m1, m2, m3, called, seq![value], pattern@, group as nat, every);
        assert forall|w: World, at: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), at, values), capture(argument(values, 0), pattern@, every, unknown)]
            all_worth(w, terms_of(given@), at, values) && text_or_none(values[0]) && (every ==> each_holds(
                pattern@,
                values[0],
            )) implies worth(w, r, at, capture(argument(values, 0), pattern@, every, unknown)) by {
            let v = values[0];
            lemma_one_again(v);
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, v));
            lemma_same_worth(w, given@[0].term, value, at, v);
            let f = takes(pattern@, group as nat, every);
            let had = captures(pattern@, group as nat, every, v);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(had) by {
                lemma_captures(w.env, pattern@, group as nat, every, v, unknown, inner);
            }
            let any: spec_fn(int, Value) -> Fate<Value> = |i: int, v: Value| Ok(v);
            lemma_captures(w.env, pattern@, group as nat, every, v, unknown, any);
            assert(comes_out(w.env, f, seq![v], had));
            lemma_call_worth(w, called, f, seq![value], at, seq![v], had);
            if every {
                assert(made_call(nothing, means::Function::List, Seq::empty()));
                lemma_nothing(w, nothing, at);
            } else {
                lemma_text_worth(w, nothing, at, Seq::empty());
            }
            assert(worth(w, nothing, at, filled_in(Value::Missing, every)));
        }
        }
    }
    r
}

/// Whether a replacement has only escapes that have a meaning in a pattern with so many
/// groups.
#[verus_spec(r =>
    ensures
        r == names_groups(new@, groups as nat),
)]
pub(super) fn is_said(new: &str, groups: usize) -> bool {
    let of = characters(new);
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= new@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == new@,
            names_groups(of@.skip(i as int), groups as nat) == names_groups(new@, groups as nat),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let rest = of@.skip(i as int);
            assert(rest[0] == of@[i as int]);
            assert(rest.skip(1) =~= of@.skip(i + 1));
            if i + 1 < of@.len() {
                assert(rest[1] == of@[i + 1]);
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
        }
        if of[i] == '\\' {
            if i + 1 >= of.len() {
                return false;
            }
            let next = of[i + 1];
            if next != '\\'
                && !(next.is_ascii_digit() && (next as u32 - '0' as u32) as usize <= groups)
            {
                return false;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    true
}

/// The replacement of `re.replace` as the module writes it: `\1` is `$1`, `\\` is `\`, and
/// a `$` is itself.
#[verus_spec(r =>
    ensures
        r@ == template(new@),
)]
pub(super) fn replacement(new: &str) -> String {
    let of = characters(new);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= new@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == new@,
            out@ + template(of@.skip(i as int)) == template(new@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost had = out@;
            let ghost rest = of@.skip(i as int);
        }
        let c = of[i];
        let escapes =
            c == '\\' && i + 1 < of.len() && (of[i + 1].is_ascii_digit() || of[i + 1] == '\\');
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= of@.skip(i + 1));
            if i + 1 < of@.len() {
                assert(rest[1] == of@[i + 1]);
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
        }
        if escapes {
            let d = of[i + 1];
            if d != '\\' {
                out.push('$');
            }
            out.push(d);
            i += 2;
            proof! {
                if d == '\\' {
                    assert(out@ =~= had + seq!['\\']);
                    assert(had + (seq!['\\'] + template(rest.skip(2))) =~= out@ + template(rest.skip(2)));
                } else {
                    assert(out@ =~= had + seq!['$', d]);
                    assert(had + (seq!['$', d] + template(rest.skip(2))) =~= out@ + template(rest.skip(2)));
                }
            }
        } else {
            if c == '$' {
                out.push('$');
            }
            out.push(c);
            i += 1;
            proof! {
                if c == '$' {
                    assert(out@ =~= had + seq!['$', '$']);
                    assert(had + (seq!['$', '$'] + template(rest.skip(1))) =~= out@ + template(rest.skip(1)));
                } else {
                    assert(out@ =~= had + seq![c]);
                    assert(had + (seq![c] + template(rest.skip(1))) =~= out@ + template(rest.skip(1)));
                }
            }
        }
    }
    proof! {
        assert(of@.skip(i as int) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    out
}

verus! {

/// The function that `re.replace` is.
spec fn swaps() -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
        case: means::Choice::Set(Case::Exact),
        first: means::Choice::Set(false),
    }
}

/// A call with a dialect and a case is `replace` with them.
#[verifier::spinoff_prover]
proof fn lemma_made_swap(first: Term, m0: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("replace"@, each(args)),
        put_in(first.formal(), "dialect"@, Dialect::Re2.formal(), m0.formal()),
        put_in(m0.formal(), "case"@, Case::Exact.formal(), r.formal()),
    ensures
        made_call(r, swaps(), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first" "call" "args" "lists" "field" "const" "open"];
    Dialect::Re2.lemma_reads();
    Case::Exact.lemma_reads();
    let of = each(args);
    lemma_calls("replace"@, of);
    lemma_option(first.formal(), "replace"@, of, "dialect"@, Dialect::Re2.formal(), m0.formal());
    lemma_option(m0.formal(), "replace"@, of, "case"@, Case::Exact.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == swaps() && crate::made::terms_say(
        of,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "replace"@, of, x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// What `replace` gives of texts.
#[verifier::spinoff_prover]
proof fn lemma_function_swaps(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        args.len() == 3,
        args[0] is Str,
        args[1] is Str,
        args[2] is Str,
    ensures
        function(e, swaps(), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Re2,
                args[1]->Str_0,
                Seq::empty(),
                Case::Exact,
                Asks::Groups,
                args[0]->Str_0,
            ) {
                None => Value::Missing,
                Some(found) => Value::Str(
                    rewritten(args[0]->Str_0, found, args[2]->Str_0, 0, false),
                ),
            },
        ),
{
    reveal(function);
    assert(as_text(args[0]) == Some(args[0]->Str_0));
    assert(as_text(args[1]) == Some(args[1]->Str_0));
    assert(as_text(args[2]) == Some(args[2]->Str_0));
}

/// What the call gives is what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_swaps(
    e: Env,
    v: Value,
    pattern: Text,
    new: Text,
    unknown: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) is Str,
        replaces(pattern, new),
    ensures
        call(e, swaps(), seq![v, Value::Str(pattern), Value::Str(template(new))], false, inner)
            == Ok::<Value, Stop>(replace(v, pattern, new, unknown)),
{
    let args = seq![v, Value::Str(pattern), Value::Str(template(new))];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= seq![one(v), Value::Str(pattern), Value::Str(template(new))]);
    reveal(call);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    lemma_function_swaps(e, own, inner);
    lemma_found(pattern, true, one(v)->Str_0);
}

} // verus!

/// A text with another for each match of a pattern.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        replaces(pattern@, new@),
    ensures
        plainly(r.formal()),
        open is None ==> forall|w: World, at: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), at, values), replace(argument(values, 0), pattern@, new@, unknown)]
            all_worth(w, terms_of(given@), at, values) && one(values[0]) is Str ==> worth(
                w,
                r,
                at,
                replace(argument(values, 0), pattern@, new@, unknown),
            ),
)]
pub(super) fn swapped(
    given: &[Given],
    pattern: &str,
    new: &str,
    open: Option<Choice<Case>>,
) -> Term {
    let with = replacement(new);
    let of = given[0].term.again();
    let what = Term::text(pattern);
    let by = Term::text(with.as_str());
    proof_decl! { let ghost (value, sought, put) = (of, what, by); }
    let args = vec![of, what, by];
    proof! {
        assert(args@ =~= seq![value, sought, put]);
        letters!["replace" "dialect" "case" "call" "args"];
    }
    let made = Term::call("replace", args);
    proof_decl! { let ghost first = made; }
    let made = made.with("dialect", Dialect::Re2);
    proof_decl! { let ghost m0 = made; }
    proof_decl! { let ghost kept = open is None; }
    let r = match open {
        None => made.with("case", Case::Exact),
        Some(case) => made.with("case", case),
    };
    proof! {
        let args = seq![value, sought, put];
        if kept {
        lemma_made_swap(first, m0, r, args);
        assert forall|w: World, at: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), at, values), replace(argument(values, 0), pattern@, new@, unknown)]
            all_worth(w, terms_of(given@), at, values) && one(values[0]) is Str implies worth(
                w,
                r,
                at,
                replace(argument(values, 0), pattern@, new@, unknown),
            ) by {
            let v = values[0];
            lemma_one_again(v);
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, v));
            lemma_same_worth(w, given@[0].term, value, at, v);
            lemma_text_worth(w, sought, at, pattern@);
            lemma_text_worth(w, put, at, with@);
            let own = seq![v, Value::Str(pattern@), Value::Str(template(new@))];
            assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], at, own[i]) by {}
            let out = replace(v, pattern@, new@, unknown);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, swaps(), own, false, inner) == Ok::<Value, Stop>(out) by {
                lemma_swaps(w.env, v, pattern@, new@, unknown, inner);
            }
            assert(comes_out(w.env, swaps(), own, out));
            lemma_call_worth(w, r, swaps(), args, at, own, out);
        }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{groups_in, is_said, replacement};

    #[test]
    fn a_pattern_has_the_groups_that_capture() {
        for (pattern, groups) in [
            ("a+", Some(0)),
            ("a(b)?", Some(1)),
            ("(?:a)(?P<n>b)", Some(1)),
            ("(?i)[(]", Some(0)),
            (r"\((a)(b)", Some(2)),
            ("a(", None),
            ("(?=a)", None),
        ] {
            assert_eq!(groups_in(pattern, false), groups, "{pattern}");
            assert_eq!(groups_in(pattern, true), groups, "{pattern}");
        }
    }

    #[test]
    fn a_replacement_names_groups_with_a_dollar_sign() {
        for (new, core) in [(r"\2.\1", "$2.$1"), ("$1", "$$1"), (r"\\", r"\")] {
            assert_eq!(replacement(new), core);
        }
    }

    #[test]
    fn a_replacement_is_said_where_each_escape_is() {
        for (new, groups, said) in [
            (r"\2.\1", 2, true),
            (r"\2.\1", 1, false),
            (r"\0$1\\", 0, true),
            (r"\.", 9, false),
            (r"a\", 9, false),
            ("", 0, true),
        ] {
            assert_eq!(is_said(new, groups), said, "{new}");
        }
    }
}
