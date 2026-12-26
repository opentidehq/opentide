//! The functions whose row says `code =`, as far as they are terms in: each
//! makes its term of the terms of a call's arguments and of what the query
//! writes in them.
//!
//! What is proved, for every world and scope: the term made is worth what the
//! call means ([`meaning::coded`]) wherever the terms given are worth what the
//! arguments mean. Each contract says which calls it speaks of.
//!
//! Verus: pending #5246
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::each as each_of_these;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, reads_lists};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{first_case, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_case, lemma_choose, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any as some_true;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words as said;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Kind;
use opentide_yaral::reading::Part;
use vstd::prelude::*;

use super::funcs::string_of;
use super::kinds::unknown;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, calls, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls,
    lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, each as each_of, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    compares, lemma_dressed, lemma_plain_options, lemma_test, put_in, put_later, says, term_opens,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_compared, lemma_each, tells, true_when};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, second, worth};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};
use opentide_semantics::words::TextSide;

/// The names that [`meaning::coded`] compares, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        verus_proof_expr! {{
            reveal_strlit("re.capture");
            reveal_strlit("re.capture_all");
            reveal_strlit("re.replace");
            reveal_strlit("arrays.length");
            reveal_strlit("strings.trim");
            reveal_strlit("strings.ltrim");
            reveal_strlit("strings.rtrim");
            reveal_strlit("strings.concat");
            reveal_strlit("strings.coalesce");
            reveal_strlit("strings.split");
            reveal_strlit("cast.as_string");
            reveal_strlit("arrays.join_string");
            reveal_strlit("arrays.min");
            reveal_strlit("math.round");
            reveal_strlit("timestamp.as_unix_seconds");
            reveal_strlit("timestamp.get_date");
            reveal_strlit("timestamp.get_day_of_week");
            reveal_strlit("timestamp.get_hour");
            reveal_strlit("timestamp.get_minute");
            reveal_strlit("timestamp.get_week");
            reveal_strlit("timestamp.get_timestamp");
            reveal_strlit("group");
        }}
    };
}

/// The arguments of a call that have a value, with the names of the named ones.
pub(super) type Arguments<'a> = [(Option<&'a str>, &'a Part)];

verus! {

/// Whether these are a call's arguments: every one has a value, and this is it.
pub open spec fn stand(c: Call, args: Seq<(Option<&str>, &Part)>) -> bool {
    &&& c.args@.len() == args.len()
    &&& forall|i: int| 0 <= i < args.len() ==> c.args@[i].value == Some(*(#[trigger] args[i]).1)
}

// ---- A call of the semantics --------------------------------------------------
/// Whether a function has no part of its own, and stops nothing: its value is
/// that of its arguments and its options.
pub open spec fn pure(f: means::Function) -> bool {
    ||| f is Capture || f is Replace || f is Size || f is Trim || f is Concat || f is Split
    ||| f is Join || f is Get || f is ListSort || f is Coalesce || f is DatePart
    ||| f is FormatTime || f is Modulo || f is Add || f is Subtract || f is Multiply
    ||| f is Divide || f is Round
    ||| f matches means::Function::Cast { on_fail, .. } && on_fail == means::Choice::Set(
        said::OnFail::Missing,
    )
    ||| f matches means::Function::ParseTime { on_fail, .. } && on_fail == means::Choice::Set(
        said::OnFail::Missing,
    )
}

/// Whether a function is another but for an option written open, which the
/// environment takes as the other's.
pub open spec fn taken_as(e: Env, f: means::Function, g: means::Function) -> bool {
    ||| f == g
    ||| match (f, g) {
        (
            means::Function::Capture { pattern, dialect, case, flags, group, no_match, all, max },
            means::Function::Capture { case: set, .. },
        ) => set == means::Choice::Set(opentide_semantics::env::taken(e, case)) && g == (
        means::Function::Capture { pattern, dialect, case: set, flags, group, no_match, all, max }),
        (
            means::Function::Replace { dialect, case, first },
            means::Function::Replace { case: set, .. },
        ) => set == means::Choice::Set(opentide_semantics::env::taken(e, case)) && g == (
        means::Function::Replace { dialect, case: set, first }),
        (means::Function::Round { half, digits }, means::Function::Round { half: set, .. }) => set
            == means::Choice::Set(opentide_semantics::env::taken(e, half)) && g == (
        means::Function::Round { half: set, digits }),
        _ => false,
    }
}

/// A call of such a function has the value [`meaning::applied`] says.
#[verifier::spinoff_prover]
proof fn lemma_applied(
    e: Env,
    f: means::Function,
    g: means::Function,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        pure(f),
        taken_as(e, f, g),
    ensures
        call(e, f, values, false, inner) == Ok::<Value, Stop>(meaning::applied(e, g, values)),
{
    reveal(call);
    reveal(function);
    match g {
        means::Function::Capture { .. } => {},
        means::Function::Replace { .. } => {},
        means::Function::Round { .. } => {},
        means::Function::Cast { .. } => {},
        means::Function::ParseTime { .. } => {},
        _ => {},
    }
}

/// A term that is read as a call of such a function is worth it, of what its
/// arguments are worth.
proof fn lemma_made(
    w: World,
    r: Term,
    f: means::Function,
    g: means::Function,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
)
    requires
        made_call(r, f, args),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        pure(f),
        taken_as(w.env, f, g),
    ensures
        worth(w, r, at, meaning::applied(w.env, g, values)),
{
    let v = meaning::applied(w.env, g, values);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(
        w,
        x,
        at,
        v,
    ) by {
        let xs = x->Call_1;
        lemma_arguments_give(w, args, xs, at, values);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(v) by {
            lemma_applied(w.env, f, g, values, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, values, v);
    }
}

/// [`crate::told::gives`], by a name of this file.
spec fn opentide_lower_gives(w: World, x: means::Term, at: Scope, v: Value) -> bool {
    crate::told::gives(w, x, at, v)
}

/// A call at its place is one still, and has no option.
proof fn lemma_placed(name: Seq<char>, args: formal::Json, first: formal::Json, r: formal::Json)
    requires
        first == call_json(name, args),
        dressed(r, first),
    ensures
        calls(r, name, args),
        forall|k: Seq<char>|
            k != "call"@ && k != "args"@ && k != "at"@ && k != "via"@ && k != "written"@
                ==> #[trigger] opentide_semantics::canonical::get(r, k) is None,
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    lemma_calls(name, args);
}

} // verus!
/// A call of a core function, at its place.
#[verus_spec(r =>
    ensures
        calls(r.formal(), name@, each(args@)),
        forall|k: Seq<char>|
            k != "call"@ && k != "args"@ && k != "at"@ && k != "via"@ && k != "written"@
                ==> #[trigger] opentide_semantics::canonical::get(r.formal(), k) is None,
)]
fn call_of(name: &str, args: Vec<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost given = args@; }
    let first = Term::call(name, args);
    proof_decl! { let ghost before = first.formal(); }
    let r = first.at(place, &[]);
    proof! { lemma_placed(name@, each(given), before, r.formal()); }
    r
}

/// A text, at its place.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(of@)),
)]
fn text_at(of: &str, place: ByteSpan) -> Term {
    let first = Term::text(of);
    proof_decl! { let ghost before = first.formal(); }
    let r = first.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(of@)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                == means::Term::Const(Value::Str(of@)) by {
                lemma_dressed_term(r.formal(), before, x);
            }
            lemma_text_worth(w, r, at, of@);
        }
    }
    r
}

verus! {

// ---- `strings.split` ----------------------------------------------------------
/// The delimiter of a call of `strings.split` in one of the forms here: "The
/// default delimiter is a comma".
pub open spec fn split_by(c: Call) -> Option<Text> {
    if c.args@.len() == 1 {
        Some(","@)
    } else if c.args@.len() == 2 {
        meaning::literal_text(c.args@[1].value->Some_0)
    } else {
        None
    }
}

} // verus!
/// The argument that `strings.split` cuts, and by what.
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] stand(c, args@) ==> match r {
            Some((of, by)) => split_by(c) == Some(by@) && c.args@[0].value == Some(*of),
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "strings.split"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        },
)]
pub(super) fn split_form<'a>(args: &Arguments<'a>) -> Option<(&'a Part, String)> {
    let r = if args.len() == 1 {
        Some((args[0].1, ",".to_owned()))
    } else if args.len() == 2 {
        match string_of(args[1].1) {
            Some(by) => Some((args[0].1, by)),
            None => None,
        }
    } else {
        None
    };
    proof! {
        assert forall|c: Call| #[trigger] stand(c, args@) implies match r {
            Some((of, by)) => split_by(c) == Some(by@) && c.args@[0].value == Some(*of),
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "strings.split"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        } by {
            names!();
            if args@.len() >= 1 {
                assert(c.args@[0].value == Some(*args@[0].1));
            }
            if args@.len() == 2 {
                assert(c.args@[1].value == Some(*args@[1].1));
            }
        }
    }
    r
}

/// `strings.split`: of an empty delimiter each character.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "strings.split"@ && split_by(c) == Some(delimiter@) && given.len() == c.args@.len()
                && worth(q.world, of, here, given[0])
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn split(of: Term, delimiter: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    if delimiter.is_empty() {
        let args = vec![of];
        proof_decl! { let ghost given_terms = args@; }
        let called = call_of("capture", args, place);
        proof_decl! { let ghost t0 = called.formal(); }
        let called = called.with("pattern", "(?s).");
        proof_decl! { let ghost t1 = called.formal(); }
        let called = called.with("dialect", "re2");
        proof_decl! { let ghost t2 = called.formal(); }
        let called = called.with("case", "exact");
        proof_decl! { let ghost t3 = called.formal(); }
        let called = called.with("group", 0u32);
        proof_decl! { let ghost t4 = called.formal(); }
        let called = called.with("all", true);
        proof_decl! { let ghost t5 = called.formal(); }
        let r = called.with("no_match", "empty");
        proof! {
            names!();
            let f = every_character();
            let json = each(given_terms);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                lemma_option(t0, "capture"@, json, "pattern"@, formal::Json::Str("(?s)."@), t1);
                lemma_option(t1, "capture"@, json, "dialect"@, formal::Json::Str("re2"@), t2);
                lemma_option(t2, "capture"@, json, "case"@, formal::Json::Str("exact"@), t3);
                lemma_option(t3, "capture"@, json, "group"@, formal::Json::Int(0), t4);
                lemma_option(t4, "capture"@, json, "all"@, formal::Json::Bool(true), t5);
                lemma_option(t5, "capture"@, json, "no_match"@, formal::Json::Str("empty"@), r.formal());
                let deep = lemma_called(r.formal(), "capture"@, json, x);
                reveal(form::function_form);
                reveal(form::capture_form);
                Dialect::Re2.lemma_reads();
                Case::Exact.lemma_reads();
                lemma_no_match_empty();
                lemma_true();
                assert(opentide_semantics::canonical::get(r.formal(), "flags"@) is None);
                assert(opentide_semantics::canonical::get(r.formal(), "max"@) is None);
            }
            assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                c.name@ == "strings.split"@ && split_by(c) == Some(delimiter@) && given.len() == c.args@.len()
                    && worth(q.world, first, here, given[0])
                    implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(q.world.env, f, seq![given[0]]));
                assert(given_terms =~= seq![first]);
                lemma_made(q.world, r, f, f, given_terms, here, seq![given[0]]);
            }
        }
        r
    } else {
        let by = text_at(delimiter, place);
        proof_decl! { let ghost second_term = by; }
        let args = vec![of, by];
        proof_decl! { let ghost given_terms = args@; }
        let r = call_of("split", args, place);
        proof! {
            names!();
            let f = means::Function::Split;
            let json = each(given_terms);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                let deep = lemma_called(r.formal(), "split"@, json, x);
                reveal(form::function_form);
            }
            assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                c.name@ == "strings.split"@ && split_by(c) == Some(delimiter@) && given.len() == c.args@.len()
                    && worth(q.world, first, here, given[0])
                    implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                let values = seq![given[0], Value::Str(delimiter@)];
                assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(q.world.env, f, values));
                assert(given_terms =~= seq![first, second_term]);
                assert(worth(q.world, given_terms[0], here, values[0]));
                assert(worth(q.world, given_terms[1], here, values[1]));
                lemma_made(q.world, r, f, f, given_terms, here, values);
            }
        }
        r
    }
}

verus! {

/// What `strings.split` without a delimiter calls.
spec fn every_character() -> means::Function {
    means::Function::Capture {
        pattern: "(?s)."@,
        dialect: means::Choice::Set(said::Dialect::Re2),
        case: means::Choice::Set(said::Case::Exact),
        flags: Seq::empty(),
        group: Some(means::CaptureGroup::Number(0)),
        no_match: means::Choice::Set(said::NoMatch::Empty),
        all: means::Choice::Set(true),
        max: None,
    }
}

/// [`crate::made::terms_say`], by a name of this file.
spec fn opentide_lower_terms(of: formal::Json, xs: Seq<means::Term>) -> bool {
    crate::made::terms_say(of, xs)
}

/// `"empty"` is read as that word.
proof fn lemma_no_match_empty()
    ensures
        form::option::<said::NoMatch>(formal::Json::Str("empty"@)) == Some(
            means::Choice::Set(said::NoMatch::Empty),
        ),
{
    reveal_strlit("empty");
    reveal_strlit("missing");
    opentide_semantics::alike::lemma_word(said::NoMatch::Empty, formal::Json::Str("empty"@));
}

/// `true` is read as itself.
proof fn lemma_true()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    opentide_semantics::alike::lemma_word(true, formal::Json::Bool(true));
}

} // verus!

// ---- Calls with one way to be read --------------------------------------------
verus! {

/// Whether a term is worth what a function gives for what the terms in it are
/// worth.
pub open spec fn gives_applied(r: Term, f: means::Function, args: Seq<Term>) -> bool {
    forall|w: World, at: Scope, values: Seq<Value>|
        #![trigger all_worth(w, args, at, values), meaning::applied(w.env, f, values)]
        all_worth(w, args, at, values) ==> worth(w, r, at, meaning::applied(w.env, f, values))
}

/// What a term read as such a call is worth.
proof fn lemma_gives_applied(r: Term, f: means::Function, args: Seq<Term>)
    requires
        made_call(r, f, args),
        pure(f),
    ensures
        gives_applied(r, f, args),
{
    assert forall|w: World, at: Scope, values: Seq<Value>|
        #![trigger all_worth(w, args, at, values), meaning::applied(w.env, f, values)]
        all_worth(w, args, at, values) implies worth(
        w,
        r,
        at,
        meaning::applied(w.env, f, values),
    ) by {
        lemma_made(w, r, f, f, args, at, values);
    }
}

/// Whether a name is that of a function that has no options.
pub open spec fn plain_call(name: Seq<char>, f: means::Function) -> bool {
    ||| name == "add"@ && f == means::Function::Add
    ||| name == "subtract"@ && f == means::Function::Subtract
    ||| name == "multiply"@ && f == means::Function::Multiply
    ||| name == "join"@ && f == means::Function::Join
    ||| name == "get"@ && f == means::Function::Get
    ||| name == "size"@ && f == means::Function::Size
    ||| name == "list_sort"@ && f == means::Function::ListSort
    ||| name == "concat"@ && f == means::Function::Concat { missing: means::Choice::Set("spread"@) }
    ||| name == "coalesce"@ && f == means::Function::Coalesce { empty: means::Choice::Set(false) }
}

} // verus!
/// A call of a function that is written without options.
#[verus_spec(r =>
    ensures
        forall|f: means::Function| #[trigger] plain_call(name@, f) ==> gives_applied(r, f, args@),
)]
fn plain_of(name: &str, args: Vec<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = call_of(name, args, place);
    proof! {
        assert forall|f: means::Function| #[trigger] plain_call(name@, f) implies gives_applied(r, f, given) by {
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            reveal_strlit("join");
            reveal_strlit("get");
            reveal_strlit("size");
            reveal_strlit("list_sort");
            reveal_strlit("concat");
            reveal_strlit("coalesce");
            let json = each(given);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                let deep = lemma_called(r.formal(), name@, json, x);
                reveal(form::function_form);
                reveal(form::concat_form);
                reveal(form::coalesce_form);
            }
            lemma_gives_applied(r, f, given);
        }
    }
    r
}

/// `cast` to text, which gives nothing where it fails.
#[verus_spec(r =>
    ensures
        gives_applied(r, meaning::converted(said::Kind::Str, None), seq![of]),
)]
fn cast_string(of: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("cast", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let r = called.with("to", "string");
    proof! {
        let f = meaning::converted(said::Kind::Str, None);
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            names!();
            lemma_option(t0, "cast"@, json, "to"@, formal::Json::Str("string"@), r.formal());
            let deep = lemma_called(r.formal(), "cast"@, json, x);
            reveal(form::function_form);
            reveal(form::cast_form);
            crate::words::Kind::Str.lemma_reads();
            assert(opentide_semantics::canonical::get(r.formal(), "on_fail"@) is None);
            assert(opentide_semantics::canonical::get(r.formal(), "unit"@) is None);
            assert(opentide_semantics::canonical::get(r.formal(), "fraction"@) is None);
        }
        lemma_gives_applied(r, f, given);
        assert(given =~= seq![first]);
    }
    r
}

// ---- `cast.as_string`, `arrays.join_string`, `strings.concat` -----------------
/// `cast.as_string`: "If you omit the default_string argument … the function
/// returns an empty string."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "cast.as_string"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                && worth(q.world, of, here, given[0]) && match default {
                    Some(d) => c.args@.len() == 2 && worth(q.world, d, here, given[1]),
                    None => c.args@.len() == 1,
                }
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn cast_as_string(of: Term, default: Option<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost (first, second_term) = (of, default); }
    let cast = cast_string(of, place);
    proof_decl! { let ghost cast_term = cast; }
    let default = match default {
        Some(of) => of,
        None => text_at("", place),
    };
    proof_decl! { let ghost other = default; }
    let args = vec![cast, default];
    proof_decl! { let ghost given_terms = args@; }
    let r = plain_of("coalesce", args, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "cast.as_string"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                && worth(q.world, first, here, given[0]) && match second_term {
                    Some(d) => c.args@.len() == 2 && worth(q.world, d, here, given[1]),
                    None => c.args@.len() == 1,
                }
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("");
            reveal_strlit("coalesce");
            let to_text = meaning::converted(said::Kind::Str, None);
            let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
            let text = meaning::applied(q.world.env, to_text, seq![given[0]]);
            let last = if c.args@.len() == 2 { given[1] } else { Value::Str(Seq::empty()) };
            assert(all_worth(q.world, seq![first], here, seq![given[0]]));
            assert(""@ =~= Seq::<char>::empty());
            assert(worth(q.world, other, here, last));
            assert(given_terms =~= seq![cast_term, other]);
            assert(all_worth(q.world, given_terms, here, seq![text, last]));
            assert(plain_call("coalesce"@, coalesce));
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(q.world.env, coalesce, seq![text, last]));
        }
    }
    r
}

/// `arrays.join_string`: "If no delimiter is provided, the empty string is
/// used."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.join_string"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                && worth(q.world, of, here, given[0]) && match delimiter {
                    Some(d) => c.args@.len() == 2 && worth(q.world, d, here, given[1]),
                    None => c.args@.len() == 1,
                }
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn joined(of: Term, delimiter: Option<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost (first, second_term) = (of, delimiter); }
    let by = match delimiter {
        Some(by) => by,
        None => text_at("", place),
    };
    proof_decl! { let ghost other = by; }
    let args = vec![of, by];
    proof_decl! { let ghost given_terms = args@; }
    let r = plain_of("join", args, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.join_string"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                && worth(q.world, first, here, given[0]) && match second_term {
                    Some(d) => c.args@.len() == 2 && worth(q.world, d, here, given[1]),
                    None => c.args@.len() == 1,
                }
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("");
            reveal_strlit("join");
            let last = if c.args@.len() == 2 { given[1] } else { Value::Str(Seq::empty()) };
            assert(""@ =~= Seq::<char>::empty());
            assert(worth(q.world, other, here, last));
            assert(given_terms =~= seq![first, other]);
            assert(all_worth(q.world, given_terms, here, seq![given[0], last]));
            assert(plain_call("join"@, means::Function::Join));
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(q.world.env, means::Function::Join, seq![given[0], last]));
        }
    }
    r
}

/// What `strings.concat` makes of one argument: "each of which can be a string,
/// integer, or float." A string literal is a text already.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, value, at, v) ==> worth(
            w,
            r,
            at,
            if literal { v } else { meaning::applied(w.env, meaning::converted(said::Kind::Str, None), seq![v]) },
        ),
)]
pub(super) fn made_text(value: Term, literal: bool, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = value; }
    let r = if literal {
        value
    } else {
        cast_string(value, place)
    };
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, first, at, v) implies worth(
            w,
            r,
            at,
            if literal { v } else { meaning::applied(w.env, meaning::converted(said::Kind::Str, None), seq![v]) },
        ) by {
            assert(all_worth(w, seq![first], at, seq![v]));
        }
    }
    r
}

/// `strings.concat` of what [`made_text`] made of each argument.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger all_worth(q.world, parts@, here, meaning::texts_of(q.world.env, c.args@, given)), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "strings.concat"@ && all_worth(q.world, parts@, here, meaning::texts_of(q.world.env, c.args@, given))
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn concat(parts: Vec<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost given_terms = parts@; }
    let r = plain_of("concat", parts, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger all_worth(q.world, given_terms, here, meaning::texts_of(q.world.env, c.args@, given)), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "strings.concat"@ && all_worth(q.world, given_terms, here, meaning::texts_of(q.world.env, c.args@, given))
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("concat");
            let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
            let texts = meaning::texts_of(q.world.env, c.args@, given);
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(q.world.env, f, texts));
            assert(plain_call("concat"@, f));
        }
    }
    r
}

// ---- An option that is open ---------------------------------------------------
verus! {

/// One of two terms is worth what the one that is taken is worth.
proof fn lemma_either(w: World, r: Term, why: Unknown, one: Term, other: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                one.formal(),
                other.formal(),
            )),
        second(w.env, why.name()) ==> worth(w, other, at, v),
        !second(w.env, why.name()) ==> worth(w, one, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(
        w,
        x,
        at,
        v,
    ) by {
        let open = x->Open_0;
        let of = open.candidates->0;
        assert(says_term(one.formal(), of[0]));
        assert(says_term(other.formal(), of[1]));
        lemma_open_term_taken(w, open, at, v);
    }
}

} // verus!

// ---- `strings.trim`, `strings.ltrim`, `strings.rtrim` -------------------------
verus! {

/// The side of a text that a function trims.
pub open spec fn side_of(name: Text) -> said::TextSide {
    if name == "strings.trim"@ {
        said::TextSide::Both
    } else if name == "strings.ltrim"@ {
        said::TextSide::Start
    } else {
        said::TextSide::End
    }
}

/// What a text is worth trimmed of these characters, none of which may be none.
pub open spec fn trimmed_of(e: Env, chars: Text, side: said::TextSide, v: Value) -> Value {
    if chars.len() == 0 {
        v
    } else {
        meaning::applied(
            e,
            means::Function::Trim { chars: Some(chars), side: means::Choice::Set(side) },
            seq![v],
        )
    }
}

} // verus!
/// Whether a text has a character.
#[verus_spec(r =>
    ensures
        r == of@.contains(wanted),
)]
fn has(of: &str, wanted: char) -> bool {
    let mut found = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            found == of@.take(iter.index() as int).contains(wanted),
    ))]
    for c in of.chars() {
        proof! {
            let n = iter.index() as int;
            let (before, after) = (of@.take(n), of@.take(n + 1));
            assert(after =~= before.push(c));
            assert(after.contains(wanted) <==> before.contains(wanted) || c == wanted) by {
                if before.contains(wanted) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == wanted;
                    assert(after[i] == wanted);
                }
                if c == wanted {
                    assert(after[n] == wanted);
                }
                if after.contains(wanted) {
                    let i = choose|i: int| 0 <= i < after.len() && after[i] == wanted;
                    if i < n {
                        assert(before[i] == wanted);
                    }
                }
            }
        }
        if c == wanted {
            found = true;
        }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    found
}

/// A text trimmed of some characters; itself where there are none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> worth(
            w,
            r,
            at,
            trimmed_of(w.env, chars@, side, v),
        ),
)]
fn cut_by(of: &Term, chars: &str, side: TextSide, place: ByteSpan) -> Term {
    let same = of.again();
    if chars.is_empty() {
        return same;
    }
    proof_decl! { let ghost first = same; }
    let args = vec![same];
    proof_decl! { let ghost given = args@; }
    let called = call_of("trim", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("chars", chars);
    proof_decl! { let ghost t1 = called.formal(); }
    let word = match side {
        TextSide::Both => "both",
        TextSide::Start => "start",
        TextSide::End => "end",
    };
    let r = called.with("side", word);
    proof! {
        names!();
        reveal_strlit("trim");
        reveal_strlit("chars");
        reveal_strlit("side");
        reveal_strlit("both");
        reveal_strlit("start");
        reveal_strlit("end");
        let f = means::Function::Trim { chars: Some(chars@), side: means::Choice::Set(side) };
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            lemma_option(t0, "trim"@, json, "chars"@, formal::Json::Str(chars@), t1);
            lemma_option(t1, "trim"@, json, "side"@, formal::Json::Str(word@), r.formal());
            let deep = lemma_called(r.formal(), "trim"@, json, x);
            reveal(form::function_form);
            reveal(form::trim_form);
            opentide_semantics::alike::lemma_word(side, formal::Json::Str(word@));
        }
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            trimmed_of(w.env, chars@, side, v),
        ) by {
            assert(given =~= seq![first]);
            assert(worth(w, first, at, v));
            lemma_made(w, r, f, f, given, at, seq![v]);
        }
    }
    r
}

/// `strings.trim` and the like: "Trims leading and trailing white spaces from a
/// given string. Also, remove unwanted characters (specified by the cutset
/// argument)". Whether white space goes too where the cutset does not name it is
/// open.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            (c.name@ == "strings.trim"@ || c.name@ == "strings.ltrim"@ || c.name@ == "strings.rtrim"@)
                && side == side_of(c.name@) && c.args@.len() == 2
                && meaning::literal_text(c.args@[1].value->Some_0) == Some(cut@)
                && given.len() == c.args@.len() && worth(q.world, *of, here, given[0])
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn trimmed(of: &Term, cut: &str, side: TextSide, place: ByteSpan) -> Term {
    let all_named = has(cut, ' ') && has(cut, '\t') && has(cut, '\r') && has(cut, '\n');
    proof_decl! {
        let ghost spaces = " \t\r\n"@;
        let ghost named = forall|i: int| 0 <= i < spaces.len() ==> cut@.contains(#[trigger] spaces[i]);
    }
    proof! {
        reveal_strlit(" \t\r\n");
        assert(spaces =~= seq![' ', '\t', '\r', '\n']);
        if all_named {
            assert forall|i: int| 0 <= i < spaces.len() implies cut@.contains(#[trigger] spaces[i]) by {}
        }
        if named {
            assert(cut@.contains(spaces[0]));
            assert(cut@.contains(spaces[1]));
            assert(cut@.contains(spaces[2]));
            assert(cut@.contains(spaces[3]));
        }
        assert(named == all_named);
    }
    if all_named {
        let r = cut_by(of, cut, side, place);
        proof! {
            assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                (c.name@ == "strings.trim"@ || c.name@ == "strings.ltrim"@ || c.name@ == "strings.rtrim"@)
                    && side == side_of(c.name@) && c.args@.len() == 2
                    && meaning::literal_text(c.args@[1].value->Some_0) == Some(cut@)
                    && given.len() == c.args@.len() && worth(q.world, *of, here, given[0])
                    implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                names!();
                assert(meaning::coded(q, c, span, given, otherwise) == trimmed_of(q.world.env, cut@, side, given[0]));
            }
        }
        r
    } else {
        let mut both = cut.to_owned();
        both.push_str(" \t\r\n");
        let one = cut_by(of, cut, side, place);
        let other = cut_by(of, both.as_str(), side, place);
        proof_decl! { let ghost (first, last) = (one, other); }
        let why = unknown("trimmed_space");
        let r = Term::open(&why, one, other);
        proof! {
            assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                (c.name@ == "strings.trim"@ || c.name@ == "strings.ltrim"@ || c.name@ == "strings.rtrim"@)
                    && side == side_of(c.name@) && c.args@.len() == 2
                    && meaning::literal_text(c.args@[1].value->Some_0) == Some(cut@)
                    && given.len() == c.args@.len() && worth(q.world, *of, here, given[0])
                    implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                names!();
                reveal_strlit("trimmed_space");
                reveal_strlit("yaral:");
                reveal_strlit("yaral:trimmed_space");
                assert(why.name() =~= "yaral:trimmed_space"@);
                assert(both@ =~= cut@ + spaces);
                let taken = if second(q.world.env, why.name()) { cut@ + spaces } else { cut@ };
                assert(meaning::coded(q, c, span, given, otherwise) == trimmed_of(q.world.env, taken, side, given[0]));
                lemma_either(q.world, r, why, first, last, here, meaning::coded(q, c, span, given, otherwise));
            }
        }
        r
    }
}

// ---- `strings.coalesce` -------------------------------------------------------
verus! {

/// Whether `strings.coalesce` stops at a value: it is there and is not `""`.
pub open spec fn filled(q: meaning::Asked, v: Value) -> bool {
    !(v is Missing) && !meaning::equals(q, said::Case::Exact, v, Value::Str(Seq::empty()))
}

/// `x != ""` written as a test holds just where `coalesce` stops.
proof fn lemma_filled(q: meaning::Asked, t: means::Test, v: Value)
    requires
        t.op is Eq,
        t.matches == means::Choice::Set(said::Quantor::Any),
        t.case == means::Choice::Set(said::Case::Exact),
        t.convert is None,
        t.elements == means::Choice::Set(said::Elements::Any),
        t.negated == means::Choice::Set(true),
        t.missing == means::Choice::Set(Truth::False),
        t.both_missing == means::Choice::Set(Truth::False),
        !(v is List),
    ensures
        (test(q.world.env, q.world.module.tokenizers, t, v, seq![Value::Str(Seq::empty())]) is True)
            == filled(q, v),
{
    reveal(test);
    let e = q.world.env;
    let values = seq![Value::Str(Seq::empty())];
    let same = means::Test {
        test: means::Term::Const(v),
        op: means::Op::Eq,
        values: Seq::empty(),
        matches: means::Choice::Set(said::Quantor::Any),
        case: means::Choice::Set(said::Case::Exact),
        convert: None,
        elements: means::Choice::Set(said::Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    };
    lemma_compared(values);
    let c = compare(e, q.world.module.tokenizers, t, v, values[0]);
    assert(c == compare(e, Map::empty(), same, v, values[0]));
    let each = |own: Map<Text, Text>, p: means::Test|
        values.map_values(|u: Value| compare(e, own, p, v, u));
    assert(each(q.world.module.tokenizers, t) =~= seq![c]);
    assert(each(Map::empty(), same) =~= seq![c]);
    assert(some_true(seq![c]) is True <==> c is True) by {
        if c is True {
            assert(seq![c].contains(seq![c][0]));
        }
    }
    assert(some_true(seq![c]) is Unknown <==> c is Unknown) by {
        assert(seq![c].contains(seq![c][0]));
    }
}

/// The reading of `x != ""` as [`ne_empty`] writes it.
proof fn lemma_ne_reading(
    first: formal::Json,
    second: formal::Json,
    of: Term,
    empty: Term,
    p: means::Predicate,
)
    requires
        compares(first, of.formal(), Op::Eq(None), each_of(seq![empty]), Truth::False.formal()),
        put_in(first, "negated"@, formal::Json::Bool(true), second),
        says(second, p),
    ensures
        p matches means::Predicate::Test(t) && t.op is Eq && t.case == means::Choice::Set(
            said::Case::Exact,
        ) && t.matches == means::Choice::Set(said::Quantor::Any) && t.elements
            == means::Choice::Set(said::Elements::Any) && t.negated == means::Choice::Set(true)
            && t.missing == means::Choice::Set(Truth::False) && t.both_missing
            == means::Choice::Set(Truth::False) && t.convert is None && says_term(
            of.formal(),
            t.test,
        ) && t.values.len() == 1 && says_term(empty.formal(), t.values[0]),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    Truth::False.lemma_reads();
    let missing = Truth::False.formal();
    let values = each_of(seq![empty]);
    lemma_plain_options(first, of.formal(), Op::Eq(None), values, missing);
    assert forall|k: Seq<char>| !put_later(k) implies #[trigger] opentide_semantics::canonical::get(
        second,
        k,
    ) == opentide_semantics::canonical::get(first, k) by {}
    lemma_test(first, second, of.formal(), Op::Eq(None), values, missing, p);
    let yes = formal::Json::Bool(true);
    opentide_semantics::alike::lemma_word(true, yes);
    let t = p->Test_0;
    assert(values->List_0[0] == empty.formal());
}

} // verus!
/// `of != ""`, at its place.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, v: Value|
            #![trigger worth(q.world, of, at, v), filled(q, v)]
            worth(q.world, of, at, v) && !(v is List) ==> true_when(q.world, r, at, filled(q, v)),
)]
fn ne_empty(of: Term, place: ByteSpan) -> Predicate {
    proof_decl! { let ghost first_term = of; }
    let empty = text_at("", place);
    proof_decl! { let ghost empty_term = empty; }
    let values = vec![empty];
    proof_decl! { let ghost given = values@; }
    let test = Predicate::test(of, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost t0 = test.formal(); }
    let negated = test.negated();
    proof_decl! { let ghost t1 = negated.formal(); }
    let r = negated.at(place, &[]);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert(given =~= seq![empty_term]);
        assert forall|q: meaning::Asked, at: Scope, v: Value|
            #![trigger worth(q.world, first_term, at, v), filled(q, v)]
            worth(q.world, first_term, at, v) && !(v is List) implies true_when(q.world, r, at, filled(q, v)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(q.world, p, at, filled(q, v)) by {
                lemma_dressed(r.formal(), t1, p);
                lemma_ne_reading(t0, t1, first_term, empty_term, p);
                let t = p->Test_0;
                assert(worth(q.world, empty_term, at, Value::Str(Seq::empty())));
                assert(gives(q.world, t.test, at, v));
                assert(gives(q.world, t.values[0], at, Value::Str(Seq::empty())));
                lemma_filled_tells(q, t, at, v);
            }
        }
    }
    r
}

verus! {

/// Such a test tells whether `coalesce` stops.
proof fn lemma_filled_tells(q: meaning::Asked, t: means::Test, at: Scope, v: Value)
    requires
        t.op is Eq,
        t.matches == means::Choice::Set(said::Quantor::Any),
        t.case == means::Choice::Set(said::Case::Exact),
        t.convert is None,
        t.elements == means::Choice::Set(said::Elements::Any),
        t.negated == means::Choice::Set(true),
        t.missing == means::Choice::Set(Truth::False),
        t.both_missing == means::Choice::Set(Truth::False),
        !(v is List),
        t.values.len() == 1,
        gives(q.world, t.test, at, v),
        gives(q.world, t.values[0], at, Value::Str(Seq::empty())),
    ensures
        tells(q.world, means::Predicate::Test(t), at, filled(q, v)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Test(t);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        q.world,
        p,
        here,
    ) matches Ok(u) && (u is True <==> filled(q, v))) by {
        lemma_pred(q.world, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1).part(0), at));
        let values = each_of_these(t.values.len(), nth_term(q.world, t.values, here.part(1)));
        lemma_each(t.values.len(), nth_term(q.world, t.values, here.part(1)));
        assert(nth_term(q.world, t.values, here.part(1))(0) == term(
            q.world,
            t.values[0],
            here.part(1).part(0),
        ));
        assert(values matches Ok(of) && of =~= seq![Value::Str(Seq::empty())]);
        lemma_filled(q, t, v);
    }
}

/// The first case of `strings.coalesce` from `i` on that holds is the value
/// that [`meaning::coalesced`] finds.
proof fn lemma_coalesced_from(
    q: meaning::Asked,
    ps: Seq<(means::Predicate, means::Term)>,
    given: Seq<Value>,
    here: Scope,
    i: nat,
)
    requires
        ps.len() == given.len(),
        i <= given.len(),
        forall|k: int|
            0 <= k < given.len() ==> !((#[trigger] given[k]) is List) && tells(
                q.world,
                ps[k].0,
                here,
                filled(q, given[k]),
            ) && gives(q.world, ps[k].1, here, given[k]),
    ensures
        match first_case(q.world, ps, here, i) {
            Ok(Some(v)) => v == meaning::coalesced(q, given, i),
            Ok(None) => meaning::coalesced(q, given, i) == Value::Str(Seq::empty()),
            Err(_) => false,
        },
    decreases given.len() - i,
{
    reveal(tells);
    reveal(gives);
    lemma_case(q.world, ps, here, i);
    if i < given.len() {
        let k = i as int;
        assert(alike(here.part(i), here));
        assert(filled(q, given[k]) ==> meaning::coalesced(q, given, i) == given[k]);
        assert(tells(q.world, ps[k].0, here, filled(q, given[k])));
        assert(gives(q.world, ps[k].1, here, given[k]));
        lemma_coalesced_from(q, ps, given, here, i + 1);
    }
}

} // verus!
/// `strings.coalesce`: "returns the value of the first expression that does not
/// evaluate to an empty string … If all arguments evaluate to an empty string,
/// the function call returns an empty string."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger all_worth(q.world, values@, here, given), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "strings.coalesce"@ && all_worth(q.world, values@, here, given)
                && (forall|i: int| 0 <= i < given.len() ==> !((#[trigger] given[i]) is List))
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn coalesced(values: Vec<Term>, place: ByteSpan) -> Term {
    proof_decl! { let ghost all = values@; }
    let mut cases: Vec<(Predicate, Term)> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            cases@.len() == iter.index(),
            forall|k: int|
                0 <= k < cases@.len() ==> (#[trigger] cases@[k]).1.formal() == all[k].formal()
                    && forall|q: meaning::Asked, at: Scope, v: Value|
                        worth(q.world, all[k], at, v) && !(v is List) ==> #[trigger] true_when(
                            q.world,
                            cases@[k].0,
                            at,
                            filled(q, v),
                        ),
    ))]
    for value in values {
        let same = value.again();
        proof_decl! { let ghost again = same; }
        let test = ne_empty(same, place);
        proof! {
            assert forall|q: meaning::Asked, at: Scope, v: Value|
                worth(q.world, value, at, v) && !(v is List) implies #[trigger] true_when(q.world, test, at, filled(q, v)) by {
                assert(worth(q.world, again, at, v));
            }
        }
        cases.push((test, value));
    }
    let otherwise = text_at("", place);
    proof_decl! { let ghost (made, rest) = (cases@, otherwise); }
    let r = Term::choose(cases, Some(otherwise));
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger all_worth(q.world, all, here, given), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "strings.coalesce"@ && all_worth(q.world, all, here, given)
                && (forall|i: int| 0 <= i < given.len() ==> !((#[trigger] given[i]) is List))
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            let v = meaning::coalesced(q, given, 0);
            assert(meaning::coded(q, c, span, given, otherwise) == v);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(q.world, x, here, v) by {
                let (ps, other) = (x->Choose_0, x->Choose_1);
                assert(worth(q.world, rest, here, Value::Str(Seq::empty())));
                assert(says_term(rest.formal(), *other->0));
                assert forall|k: int| 0 <= k < given.len() implies !((#[trigger] given[k]) is List)
                    && tells(q.world, ps[k].0, here, filled(q, given[k])) && gives(q.world, ps[k].1, here, given[k]) by {
                    assert(worth(q.world, all[k], here, given[k]));
                    assert(true_when(q.world, made[k].0, here, filled(q, given[k])));
                    assert(says(made[k].0.formal(), ps[k].0));
                    assert(says_term(made[k].1.formal(), ps[k].1));
                }
                lemma_choice(q, ps, *other->0, given, here);
            }
        }
    }
    r
}

verus! {

/// What is told at a place is told at every place like it.
proof fn lemma_from_here(
    w: World,
    p: means::Predicate,
    x: means::Term,
    at: Scope,
    here: Scope,
    holds: bool,
    v: Value,
)
    requires
        tells(w, p, at, holds),
        gives(w, x, at, v),
        alike(here, at),
    ensures
        tells(w, p, here, holds),
        gives(w, x, here, v),
{
    reveal(tells);
    reveal(gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (pred(w, p, there) matches Ok(
        t,
    ) && (t is True <==> holds)) by {
        assert(alike(there, at));
    }
    assert forall|there: Scope| #[trigger] alike(there, here) implies (term(w, x, there) matches Ok(
        u,
    ) && u == v) by {
        assert(alike(there, at));
    }
}

/// Such a choice has the value [`meaning::coalesced`] says.
proof fn lemma_choice(
    q: meaning::Asked,
    ps: Seq<(means::Predicate, means::Term)>,
    other: means::Term,
    given: Seq<Value>,
    at: Scope,
)
    requires
        ps.len() == given.len(),
        gives(q.world, other, at, Value::Str(Seq::empty())),
        forall|k: int|
            0 <= k < given.len() ==> !((#[trigger] given[k]) is List) && tells(
                q.world,
                ps[k].0,
                at,
                filled(q, given[k]),
            ) && gives(q.world, ps[k].1, at, given[k]),
    ensures
        gives(
            q.world,
            means::Term::Choose(ps, Some(Box::new(other))),
            at,
            meaning::coalesced(q, given, 0),
        ),
{
    reveal(gives);
    let x = means::Term::Choose(ps, Some(Box::new(other)));
    let v = meaning::coalesced(q, given, 0);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(
        q.world,
        x,
        here,
    ) matches Ok(u) && u == v) by {
        lemma_choose(q.world, ps, Some(Box::new(other)), here);
        assert forall|k: int| 0 <= k < given.len() implies !((#[trigger] given[k]) is List)
            && tells(q.world, ps[k].0, here, filled(q, given[k])) && gives(
            q.world,
            ps[k].1,
            here,
            given[k],
        ) by {
            lemma_from_here(q.world, ps[k].0, ps[k].1, at, here, filled(q, given[k]), given[k]);
        }
        lemma_coalesced_from(q, ps, given, here, 0);
        assert(alike(here.part(ps.len()), at));
    }
}

} // verus!
