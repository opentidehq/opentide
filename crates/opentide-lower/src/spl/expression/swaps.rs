//! `replace` of the module: a text with another for each match of a regular expression, and
//! whether there is a match.
//!
//! What is proved: [`swap`] is worth what [`swapped_in`] says and [`hit`] holds where
//! [`is_hit`] does, for each value that a term may be worth; and [`template_of`] writes a
//! replacement of Splunk's so that the module puts the same text for each match.
use super::called::is_there;
#[cfg(verus_keep_ghost)]
use super::finds::is_case_of;
use super::finds::pattern;
#[cfg(verus_keep_ghost)]
use super::sides::of_a_list;
#[cfg(verus_keep_ghost)]
use super::texted::in_order;
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_find, lemma_has_text,
    lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::{put, reference};
use crate::spl::time::characters;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, filled, function, group_of, group_text, numbered_group, rewritten, some_list,
    some_missing,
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
use opentide_semantics::same_case::lemma_regex_flag_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, digits_value, find, leading, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

verus! {

// ---- What the two give
/// The matches of a pattern in a text, none where the module does not read the pattern.
pub(in crate::spl) open spec fn found_in(pattern: Text, s: Text) -> Option<Seq<Match>> {
    regex_matches(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups, s)
}

/// What the module's `replace` gives of a value.
pub(in crate::spl) open spec fn swapped_in(v: Value, pattern: Text, new: Text) -> Value {
    match v {
        Value::Missing | Value::List(_) => Value::Missing,
        _ => match as_text(v) {
            Some(s) => match found_in(pattern, s) {
                Some(found) => Value::Str(rewritten(s, found, new, 0, false)),
                None => Value::Missing,
            },
            None => Value::Missing,
        },
    }
}

/// The same for the first match alone.
pub(in crate::spl) open spec fn first_swapped_in(v: Value, pattern: Text, new: Text) -> Value {
    match v {
        Value::Missing | Value::List(_) => Value::Missing,
        _ => match as_text(v) {
            Some(s) => match found_in(pattern, s) {
                Some(found) => Value::Str(rewritten(s, found, new, 0, true)),
                None => Value::Missing,
            },
            None => Value::Missing,
        },
    }
}

/// Whether a value is one text in which a pattern is found.
pub(super) open spec fn is_hit(v: Value, pattern: Text) -> bool {
    &&& !(v is Missing) && !(v is List)
    &&& as_text(v) matches Some(s) && found_in(pattern, s) matches Some(found) && found.len() > 0
}

/// The same matches with the letter case beside the pattern, for all of them or the first.
proof fn lemma_found_by(pattern: Text, bare: Text, case: Case, asks: Asks, s: Text)
    requires
        is_case_of(pattern, bare, case),
        asks is Groups || asks is First,
    ensures
        regex_matches(Dialect::Pcre, bare, Seq::empty(), case, asks, s) == found_in(pattern, s),
{
    if case == Case::Simple {
        lemma_regex_flag_in(Dialect::Pcre, bare, Seq::empty(), asks, s);
    }
    reveal(regex_matches);
    reveal(opentide_semantics::text::read_pattern);
}

// ---- `replace`
/// The function that `replace` is.
spec fn swaps(case: Case, first: bool) -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Pcre), Seq::empty())),
        case: means::Choice::Set(case),
        first: means::Choice::Set(first),
    }
}

/// A call with a dialect and a case is `replace` with them.
#[verifier::spinoff_prover]
proof fn lemma_made_swap(first: Term, m0: Term, r: Term, args: Seq<Term>, case: Case)
    requires
        first.formal() == call_json("replace"@, each(args)),
        put_in(first.formal(), "dialect"@, Dialect::Pcre.formal(), m0.formal()),
        put_in(m0.formal(), "case"@, case.formal(), r.formal()),
    ensures
        made_call(r, swaps(case, false), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first" "call" "args" "lists" "field" "const" "open"];
    Dialect::Pcre.lemma_reads();
    case.lemma_reads();
    let of = each(args);
    lemma_calls("replace"@, of);
    lemma_option(first.formal(), "replace"@, of, "dialect"@, Dialect::Pcre.formal(), m0.formal());
    lemma_option(m0.formal(), "replace"@, of, "case"@, case.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == swaps(case, false) && terms_say(of, xs)) by {
        let deep = lemma_called(r.formal(), "replace"@, of, x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// The same with `first`.
#[verifier::spinoff_prover]
proof fn lemma_made_swap_first(
    first: Term,
    m0: Term,
    m1: Term,
    r: Term,
    args: Seq<Term>,
    case: Case,
)
    requires
        first.formal() == call_json("replace"@, each(args)),
        put_in(first.formal(), "dialect"@, Dialect::Pcre.formal(), m0.formal()),
        put_in(m0.formal(), "case"@, case.formal(), m1.formal()),
        put_in(m1.formal(), "first"@, formal::Json::Bool(true), r.formal()),
    ensures
        made_call(r, swaps(case, true), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first" "call" "args" "lists" "field" "const" "open"];
    Dialect::Pcre.lemma_reads();
    case.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    let of = each(args);
    lemma_calls("replace"@, of);
    lemma_option(first.formal(), "replace"@, of, "dialect"@, Dialect::Pcre.formal(), m0.formal());
    lemma_option(m0.formal(), "replace"@, of, "case"@, case.formal(), m1.formal());
    lemma_option(m1.formal(), "replace"@, of, "first"@, formal::Json::Bool(true), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == swaps(case, true) && terms_say(of, xs)) by {
        let deep = lemma_called(r.formal(), "replace"@, of, x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// What it gives of a value and two texts.
#[verifier::spinoff_prover]
proof fn lemma_function_swaps(
    e: Env,
    case: Case,
    args: Seq<Value>,
    first: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 3,
        as_text(args[0]) is Some,
        args[1] is Str,
        args[2] is Str,
    ensures
        function(e, swaps(case, first), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Pcre,
                args[1]->Str_0,
                Seq::empty(),
                case,
                if first {
                    Asks::First
                } else {
                    Asks::Groups
                },
                as_text(args[0])->0,
            ) {
                None => Value::Missing,
                Some(found) => Value::Str(
                    rewritten(as_text(args[0])->0, found, args[2]->Str_0, 0, first),
                ),
            },
        ),
{
    reveal(function);
    assert(as_text(args[1]) == Some(args[1]->Str_0));
    assert(as_text(args[2]) == Some(args[2]->Str_0));
}

/// What the call gives.
#[verifier::spinoff_prover]
proof fn lemma_swaps(
    e: Env,
    v: Value,
    pattern: Text,
    bare: Text,
    case: Case,
    new: Text,
    first: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) == v,
        is_case_of(pattern, bare, case),
    ensures
        call(e, swaps(case, first), seq![v, Value::Str(bare), Value::Str(new)], false, inner)
            == Ok::<Value, Stop>(
            if first {
                first_swapped_in(v, pattern, new)
            } else {
                swapped_in(v, pattern, new)
            },
        ),
{
    let args = seq![v, Value::Str(bare), Value::Str(new)];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= args);
    reveal(call);
    lemma_has_text(v);
    if v is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    } else if v is List {
        assert(own[0] is List);
        assert(some_list(own, 0));
        assert(!some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        lemma_function_swaps(e, case, own, first, inner);
        lemma_found_by(
            pattern,
            bare,
            case,
            if first {
                Asks::First
            } else {
                Asks::Groups
            },
            as_text(v)->0,
        );
    }
}

// ---- `capture`
/// The function that asks for the first match.
spec fn first_match(bare: Text, case: Case) -> means::Function {
    means::Function::Capture {
        pattern: bare,
        dialect: means::Choice::Set(Dialect::Pcre),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(0)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// A call with a pattern, a dialect, a case and the whole match is `capture` with them.
#[verifier::spinoff_prover]
proof fn lemma_made_first(
    first: Term,
    m0: Term,
    m1: Term,
    m2: Term,
    r: Term,
    args: Seq<Term>,
    bare: Text,
    case: Case,
)
    requires
        first.formal() == call_json("capture"@, each(args)),
        put_in(first.formal(), "pattern"@, formal::Json::Str(bare), m0.formal()),
        put_in(m0.formal(), "dialect"@, Dialect::Pcre.formal(), m1.formal()),
        put_in(m1.formal(), "case"@, case.formal(), m2.formal()),
        put_in(m2.formal(), "group"@, formal::Json::Int(0), r.formal()),
    ensures
        made_call(r, first_match(bare, case), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "flags" "group" "no_match" "all" "max" "call" "args" "lists" "field" "const" "open"];
    Dialect::Pcre.lemma_reads();
    case.lemma_reads();
    let of = each(args);
    lemma_calls("capture"@, of);
    lemma_option(first.formal(), "capture"@, of, "pattern"@, formal::Json::Str(bare), m0.formal());
    lemma_option(m0.formal(), "capture"@, of, "dialect"@, Dialect::Pcre.formal(), m1.formal());
    lemma_option(m1.formal(), "capture"@, of, "case"@, case.formal(), m2.formal());
    lemma_option(m2.formal(), "capture"@, of, "group"@, formal::Json::Int(0), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == first_match(bare, case) && terms_say(
        of,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "capture"@, of, x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

/// The first match of a pattern in a value, whole.
spec fn first_in(v: Value, pattern: Text) -> Value {
    match v {
        Value::Missing | Value::List(_) => Value::Missing,
        _ => match as_text(v) {
            Some(s) => match found_in(pattern, s) {
                Some(found) => if found.len() == 0 {
                    Value::Missing
                } else {
                    match group_of(found[0], CaptureGroup::Number(0)) {
                        Some(s) => Value::Str(s),
                        None => Value::Missing,
                    }
                },
                None => Value::Missing,
            },
            None => Value::Missing,
        },
    }
}

/// It is there where the pattern is found.
proof fn lemma_first_there(v: Value, pattern: Text)
    ensures
        there(first_in(v, pattern)) == is_hit(v, pattern),
{
    if let Some(s) = as_text(v) {
        crate::texts::groups::lemma_match_groups(
            Dialect::Pcre,
            pattern,
            Case::Exact,
            Asks::Groups,
            s,
        );
        reveal(regex_matches);
    }
}

/// What `capture` gives of a value that has a text.
#[verifier::spinoff_prover]
proof fn lemma_function_first(
    e: Env,
    bare: Text,
    case: Case,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 1,
        as_text(args[0]) is Some,
    ensures
        function(e, first_match(bare, case), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Pcre,
                bare,
                Seq::empty(),
                case,
                Asks::First,
                as_text(args[0])->0,
            ) {
                None => Value::Missing,
                Some(found) => if found.len() == 0 {
                    Value::Missing
                } else {
                    match group_of(found[0], CaptureGroup::Number(0)) {
                        Some(s) => Value::Str(s),
                        None => Value::Missing,
                    }
                },
            },
        ),
{
    reveal(function);
}

/// What the call gives.
#[verifier::spinoff_prover]
proof fn lemma_first(
    e: Env,
    v: Value,
    pattern: Text,
    bare: Text,
    case: Case,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) == v,
        is_case_of(pattern, bare, case),
    ensures
        call(e, first_match(bare, case), seq![v], false, inner) == Ok::<Value, Stop>(
            first_in(v, pattern),
        ),
{
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    reveal(call);
    lemma_has_text(v);
    if v is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    } else if v is List {
        assert(own[0] is List);
        assert(some_list(own, 0));
        assert(!some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        lemma_function_first(e, bare, case, own, inner);
        lemma_found_by(pattern, bare, case, Asks::First, as_text(v)->0);
    }
}

} // verus!
/// A value with another text for each match of a pattern.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            ==> worth(w, r, at, swapped_in(v, regex@, new@)),
)]
pub(super) fn swap(of: Term, regex: &str, new: &str) -> Term {
    let (bare, case) = pattern(regex);
    let what = Term::text(bare);
    let by = Term::text(new);
    let args = vec![of, what, by];
    proof_decl! { let ghost given = args@; }
    let made = Term::call("replace", args);
    proof_decl! { let ghost first = made; }
    let made = made.with("dialect", Dialect::Pcre);
    proof_decl! { let ghost m0 = made; }
    let r = made.with("case", case);
    proof! {
        assert(given =~= seq![of, what, by]);
        letters!["replace" "dialect" "case" "call" "args"];
        lemma_made_swap(first, m0, r, given, case);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            implies worth(w, r, at, swapped_in(v, regex@, new@)) by {
            lemma_text_worth(w, what, at, bare@);
            lemma_text_worth(w, by, at, new@);
            let own = seq![v, Value::Str(bare@), Value::Str(new@)];
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, own[i]) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            let out = swapped_in(v, regex@, new@);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, swaps(case, false), own, false, inner) == Ok::<Value, Stop>(out) by {
                lemma_swaps(w.env, v, regex@, bare@, case, new@, false, inner);
            }
            assert(comes_out(w.env, swaps(case, false), own, out));
            lemma_call_worth(w, r, swaps(case, false), given, at, own, out);
        }
    }
    r
}

/// [`swap`], for the first match alone.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            ==> worth(w, r, at, first_swapped_in(v, regex@, new@)),
)]
pub(super) fn swap_first(of: Term, regex: &str, new: &str) -> Term {
    let (bare, case) = pattern(regex);
    let what = Term::text(bare);
    let by = Term::text(new);
    let args = vec![of, what, by];
    proof_decl! { let ghost given = args@; }
    let made = Term::call("replace", args);
    proof_decl! { let ghost first = made; }
    let made = made.with("dialect", Dialect::Pcre);
    proof_decl! { let ghost m0 = made; }
    let made = made.with("case", case);
    proof_decl! { let ghost m1 = made; }
    let r = made.with("first", true);
    proof! {
        assert(given =~= seq![of, what, by]);
        letters!["replace" "dialect" "case" "first" "call" "args"];
        lemma_made_swap_first(first, m0, m1, r, given, case);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            implies worth(w, r, at, first_swapped_in(v, regex@, new@)) by {
            lemma_text_worth(w, what, at, bare@);
            lemma_text_worth(w, by, at, new@);
            let own = seq![v, Value::Str(bare@), Value::Str(new@)];
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, own[i]) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            let out = first_swapped_in(v, regex@, new@);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, swaps(case, true), own, false, inner) == Ok::<Value, Stop>(out) by {
                lemma_swaps(w.env, v, regex@, bare@, case, new@, true, inner);
            }
            assert(comes_out(w.env, swaps(case, true), own, out));
            lemma_call_worth(w, r, swaps(case, true), given, at, own, out);
        }
    }
    r
}

/// Whether a pattern is found in a value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            ==> true_when(w, r, at, is_hit(v, regex@)),
)]
pub(super) fn hit(of: Term, regex: &str) -> Predicate {
    let (bare, case) = pattern(regex);
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let made = Term::call("capture", args);
    proof_decl! { let ghost first = made; }
    let made = made.with("pattern", bare);
    proof_decl! { let ghost m0 = made; }
    let made = made.with("dialect", Dialect::Pcre);
    proof_decl! { let ghost m1 = made; }
    let made = made.with("case", case);
    proof_decl! { let ghost m2 = made; }
    let whole = made.with("group", 0u32);
    proof_decl! { let ghost called = whole; }
    let r = is_there(whole, true);
    proof! {
        assert(given =~= seq![of]);
        letters!["capture" "pattern" "dialect" "case" "group" "call" "args"];
        lemma_made_first(first, m0, m1, m2, called, given, bare@, case);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
            implies true_when(w, r, at, is_hit(v, regex@)) by {
            let own = seq![v];
            let out = first_in(v, regex@);
            let f = first_match(bare@, case);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, own, false, inner) == Ok::<Value, Stop>(out) by {
                lemma_first(w.env, v, regex@, bare@, case, inner);
            }
            assert(comes_out(w.env, f, own, out));
            lemma_call_worth(w, called, f, given, at, own, out);
            lemma_first_there(v, regex@);
        }
    }
    r
}

verus! {

// ---- The replacement
/// A replacement as the module writes it, for a pattern of so many groups: `\1` is `${1}`
/// where there is such a group and else stays, `\\` is a backslash, and `$` is `$$`.
pub(super) open spec fn template(new: Text, groups: nat) -> Text
    decreases new.len(),
{
    if new.len() == 0 {
        new
    } else if new.len() >= 2 && new[0] == '\\' && new[1] == '\\' {
        seq!['\\'] + template(new.skip(2), groups)
    } else if refers(new) {
        named(new, groups) + template(new.skip(reference(new) as int), groups)
    } else {
        itself(new[0]) + template(new.skip(1), groups)
    }
}

/// Whether a text begins with a backslash and digits.
pub(super) open spec fn refers(new: Text) -> bool {
    new.len() >= 2 && new[0] == '\\' && leading(new.skip(1)) > 0 && reference(new) <= new.len()
}

/// Those as the module writes them.
pub(super) open spec fn named(new: Text, groups: nat) -> Text {
    let many = reference(new) as int;
    let digits = new.subrange(1, many);
    if digits_value(digits) <= groups {
        seq!['$', '{'] + digits + seq!['}']
    } else {
        new.take(many)
    }
}

/// A character that is itself.
pub(in crate::spl) open spec fn itself(c: char) -> Text {
    if c == '$' {
        seq!['$', '$']
    } else {
        seq![c]
    }
}

/// The digits that a text begins with are digits.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        leading(s.take(leading(s) as int)) == leading(s),
        forall|i: int| 0 <= i < leading(s) ==> '0' <= #[trigger] s[i] && s[i] <= '9',
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        let rest = s.skip(1);
        lemma_leading(rest);
        let front = s.take(leading(s) as int);
        assert(front.skip(1) =~= rest.take(leading(rest) as int));
        assert forall|i: int| 0 <= i < leading(s) implies '0' <= #[trigger] s[i] && s[i] <= '9' by {
            if i > 0 {
                assert(s[i] == rest[i - 1]);
            }
        }
    }
}

/// Characters without a dollar sign stay as they are.
proof fn lemma_plain_filled(a: Text, b: Text, m: Match)
    requires
        !a.contains('$'),
    ensures
        filled(a + b, m) == a + filled(b, m),
    decreases a.len(),
{
    if a.len() > 0 {
        let rest = a.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] != '$' by {
            assert(rest[i] == a[i + 1]);
        }
        lemma_plain_filled(rest, b, m);
        assert((a + b)[0] == a[0]);
        assert(a.contains(a[0]));
        assert((a + b).skip(1) =~= rest + b);
        assert(seq![a[0]] + (rest + filled(b, m)) =~= a + filled(b, m));
    } else {
        assert(a + b =~= b);
        assert(a + filled(b, m) =~= filled(b, m));
    }
}

/// `${12}` is the group of that number.
#[verifier::spinoff_prover]
proof fn lemma_group_filled(digits: Text, b: Text, m: Match)
    requires
        digits.len() > 0,
        leading(digits) == digits.len(),
    ensures
        filled(seq!['$', '{'] + digits + seq!['}'] + b, m) == group_text(
            numbered_group(m, digits_value(digits)),
        ) + filled(b, m),
{
    let all = seq!['$', '{'] + digits + seq!['}'] + b;
    let end = 2 + digits.len();
    lemma_leading(digits);
    lemma_find(all, '}', 2);
    assert(all[end as int] == '}');
    assert forall|i: int| 2 <= i < end implies all[i] != '}' by {
        assert(all[i] == digits[i - 2]);
    }
    assert(find(all, seq!['}'], 2) == Some(end));
    assert(all.subrange(2, end as int) =~= digits);
    assert(all.skip(end as int + 1) =~= b);
    assert(all[0] == '$' && all[1] == '{');
}

/// What the module puts for a match is what Splunk does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_template(new: Text, groups: nat, m: Match)
    requires
        m.groups.len() == groups + 1,
    ensures
        filled(template(new, groups), m) == put(new, m),
    decreases new.len(),
{
    if new.len() == 0 {
    } else if new.len() >= 2 && new[0] == '\\' && new[1] == '\\' {
        lemma_template(new.skip(2), groups, m);
        lemma_plain_filled(seq!['\\'], template(new.skip(2), groups), m);
    } else if refers(new) {
        let many = reference(new) as int;
        let digits = new.subrange(1, many);
        let rest = template(new.skip(many), groups);
        lemma_template(new.skip(many), groups, m);
        lemma_leading(new.skip(1));
        assert(digits =~= new.skip(1).take(leading(new.skip(1)) as int));
        if digits_value(digits) <= groups {
            lemma_group_filled(digits, rest, m);
        } else {
            let front = new.take(many);
            assert forall|i: int| 0 <= i < front.len() implies front[i] != '$' by {
                if i > 0 {
                    assert(front[i] == new.skip(1)[i - 1]);
                }
            }
            lemma_plain_filled(front, rest, m);
        }
    } else {
        let rest = template(new.skip(1), groups);
        lemma_template(new.skip(1), groups, m);
        if new[0] == '$' {
            let all = seq!['$', '$'] + rest;
            assert(all.skip(2) =~= rest);
            assert(all[0] == '$' && all[1] == '$');
        } else {
            assert(!seq![new[0]].contains('$'));
            lemma_plain_filled(seq![new[0]], rest, m);
        }
    }
}

/// A replacement of `sed` as the module writes it: `\` and one digit is `${d}`, and `$` is `$$`.
pub(in crate::spl) open spec fn grouped(of: Text) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else if of.len() >= 2 && of[0] == '\\' && '0' <= of[1] && of[1] <= '9' {
        seq!['$', '{'] + seq![of[1]] + seq!['}'] + grouped(of.skip(2))
    } else {
        itself(of[0]) + grouped(of.skip(1))
    }
}

/// What `sed` puts for a match: the group of a backslash and one digit, and every other character
/// itself.
pub(in crate::spl) open spec fn put_groups(of: Text, m: Match) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else if of.len() >= 2 && of[0] == '\\' && '0' <= of[1] && of[1] <= '9' {
        group_text(numbered_group(m, (of[1] as nat - 48) as nat)) + put_groups(of.skip(2), m)
    } else {
        seq![of[0]] + put_groups(of.skip(1), m)
    }
}

/// What the module puts for a match of the one is the other.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_grouped(of: Text, m: Match)
    ensures
        filled(grouped(of), m) == put_groups(of, m),
    decreases of.len(),
{
    if of.len() == 0 {
    } else if of.len() >= 2 && of[0] == '\\' && '0' <= of[1] && of[1] <= '9' {
        let digits = seq![of[1]];
        lemma_grouped(of.skip(2), m);
        reveal_with_fuel(leading, 2);
        assert(digits.skip(1) =~= Seq::empty());
        assert(digits.drop_last() =~= Seq::empty());
        assert(digits_value(digits) == (of[1] as nat - 48) as nat) by {
            reveal_with_fuel(digits_value, 2);
        }
        lemma_group_filled(digits, grouped(of.skip(2)), m);
    } else {
        let rest = grouped(of.skip(1));
        lemma_grouped(of.skip(1), m);
        if of[0] == '$' {
            let all = seq!['$', '$'] + rest;
            assert(all.skip(2) =~= rest);
            assert(all[0] == '$' && all[1] == '$');
        } else {
            assert(!seq![of[0]].contains('$'));
            lemma_plain_filled(seq![of[0]], rest, m);
        }
    }
}

/// One digit more.
proof fn lemma_digit(s: Text, from: int, to: int)
    requires
        0 <= from <= to < s.len(),
    ensures
        digits_value(s.subrange(from, to + 1)) == 10 * digits_value(s.subrange(from, to)) + (
        s[to] as nat - 48) as nat,
{
    let more = s.subrange(from, to + 1);
    assert(more.drop_last() =~= s.subrange(from, to));
    assert(more.last() == s[to]);
}

} // verus!
/// How many digits stand from a place on, and whether they write a number of a group.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r.0 == from + leading(of@.skip(from as int)),
        r.0 <= of@.len(),
        r.1 == (digits_value(of@.subrange(from as int, r.0 as int)) <= groups),
)]
fn number_at(of: &[char], from: usize, groups: usize) -> (usize, bool) {
    let mut i = from;
    // The number, where it is one of a group.
    let mut n: Option<usize> = Some(0);
    proof! { assert(of@.subrange(from as int, from as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            from + leading(of@.skip(from as int)) == i + leading(of@.skip(i as int)),
            n matches Some(n) ==> n == digits_value(of@.subrange(from as int, i as int)) && n <= groups,
            n is None ==> digits_value(of@.subrange(from as int, i as int)) > groups,
        ensures
            leading(of@.skip(i as int)) == 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let c = of[i];
        proof! {
            assert(of@.skip(i as int)[0] == c);
            assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1));
        }
        if !c.is_ascii_digit() {
            break;
        }
        proof! { lemma_digit(of@, from as int, i as int); }
        n = match n {
            Some(n) => match n.checked_mul(10) {
                Some(ten) => match ten.checked_add((c as u32 - '0' as u32) as usize) {
                    Some(n) if n <= groups => Some(n),
                    _ => None,
                },
                None => None,
            },
            None => None,
        };
        i += 1;
    }
    (i, n.is_some())
}

/// Adds a reference to a group, where one stands at a place: the place behind it, or none.
#[verus_spec(r =>
    requires
        i < of@.len(),
    ensures
        ({
            let rest = of@.skip(i as int);
            match r {
                Some(end) => {
                    &&& refers(rest)
                    &&& end == i + reference(rest) && end <= of@.len()
                    &&& final(out)@ == old(out)@ + named(rest, groups as nat)
                },
                None => !refers(rest) && final(out)@ == old(out)@,
            }
        }),
)]
fn push_reference(out: &mut String, of: &[char], i: usize, groups: usize) -> Option<usize> {
    proof_decl! {
        let ghost rest = of@.skip(i as int);
        let ghost start = i as int;
    }
    proof! {
        assert(rest[0] == of@[i as int]);
        assert(rest.skip(1) =~= of@.skip(i + 1));
    }
    if of[i] != '\\' {
        return None;
    }
    let (end, names) = number_at(of, i + 1, groups);
    if end == i + 1 {
        return None;
    }
    proof! {
        assert(end == start + reference(rest));
        assert(rest.subrange(1, reference(rest) as int) =~= of@.subrange(start + 1, end as int));
        assert(rest.take(reference(rest) as int) =~= of@.subrange(start, end as int));
    }
    if names {
        out.push('$');
        out.push('{');
        push_part(out, of, i + 1, end);
        out.push('}');
    } else {
        push_part(out, of, i, end);
    }
    proof! { assert(out@ =~= old(out)@ + named(rest, groups as nat)); }
    Some(end)
}

/// Adds what stands at a place of a replacement: the place behind it.
#[verus_spec(next =>
    requires
        i < of@.len(),
    ensures
        i < next <= of@.len(),
        final(out)@ + template(of@.skip(next as int), groups as nat) == old(out)@ + template(of@.skip(i as int), groups as nat),
)]
fn push_next(out: &mut String, of: &[char], i: usize, groups: usize) -> usize {
    proof_decl! {
        let ghost had = out@;
        let ghost rest = of@.skip(i as int);
    }
    let c = of[i];
    proof! {
        assert(rest[0] == c);
        assert(rest.skip(1) =~= of@.skip(i + 1));
        if i + 1 < of@.len() {
            assert(rest[1] == of@[i + 1]);
            assert(rest.skip(2) =~= of@.skip(i + 2));
        }
    }
    if c == '\\' && i + 1 < of.len() && of[i + 1] == '\\' {
        out.push('\\');
        proof! {
            let after = template(rest.skip(2), groups as nat);
            assert(out@ =~= had + seq!['\\']);
            assert(had + (seq!['\\'] + after) =~= out@ + after);
        }
        return i + 2;
    }
    if let Some(end) = push_reference(out, of, i, groups) {
        proof! {
            assert(rest.skip(reference(rest) as int) =~= of@.skip(end as int));
            let after = template(of@.skip(end as int), groups as nat);
            let written = named(rest, groups as nat);
            assert(had + (written + after) =~= (had + written) + after);
        }
        return end;
    }
    if c == '$' {
        out.push('$');
    }
    out.push(c);
    proof! {
        assert(out@ =~= had + itself(c));
        let after = template(rest.skip(1), groups as nat);
        assert(had + (itself(c) + after) =~= out@ + after);
    }
    i + 1
}

/// A replacement as the module writes it ([`template`]).
#[verus_spec(r =>
    ensures
        r@ == template(new@, groups as nat),
)]
pub(super) fn template_of(new: &str, groups: usize) -> String {
    let of = characters(new);
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(of@.skip(0) =~= new@);
        assert(out@ + template(new@, groups as nat) =~= template(new@, groups as nat));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == new@,
            out@ + template(of@.skip(i as int), groups as nat) == template(new@, groups as nat),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        i = push_next(&mut out, &of, i, groups);
    }
    proof! {
        assert(of@.skip(i as int) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    out
}

/// Some characters more at the end of a text.
#[verus_spec(
    requires
        from <= to <= of@.len(),
    ensures
        final(out)@ == old(out)@ + of@.subrange(from as int, to as int),
)]
fn push_part(out: &mut String, of: &[char], from: usize, to: usize) {
    let mut i = from;
    proof! { assert(out@ =~= old(out)@ + of@.subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == old(out)@ + of@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + of@.subrange(from as int, i as int)); }
    }
}

#[cfg(test)]
mod tests {
    use super::template_of;

    #[test]
    fn a_replacement_names_the_groups_that_the_pattern_has() {
        for (new, groups, core) in [
            (r"\2.\1", 2, "${2}.${1}"),
            (r"a\2", 1, r"a\2"),
            (r"\0", 0, "${0}"),
            (r"\12", 12, "${12}"),
            (r"\12", 2, r"\12"),
            (r"\01", 1, "${01}"),
            (r"\99999999999999999999999", 1, r"\99999999999999999999999"),
            (r"\\1", 1, r"\1"),
            (r"\a\", 1, r"\a\"),
            ("$1$", 1, "$$1$$"),
            ("", 1, ""),
        ] {
            assert_eq!(template_of(new, groups), core, "{new} of {groups}");
        }
    }
}
