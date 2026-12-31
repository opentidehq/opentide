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
use opentide_semantics::dated;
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
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{first_case, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    lemma_case, lemma_choose, lemma_element, lemma_open_term as lemma_open_value, lemma_pred,
    nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any as some_true;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words as said;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Call;
use opentide_yaral::reading::{Kind, Part};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use super::funcs::{plain_format, string_of, weeks, zone_of};
#[cfg(verus_keep_ghost)]
use super::kinds::reads_case;
use super::kinds::unknown;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, calls, is_filtered, lemma_arguments_give, lemma_call_gives, lemma_called,
    lemma_calls, lemma_filtered_list, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, each as each_of, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    compares, lemma_dressed, lemma_plain_options, lemma_test, put_in, put_later, says, term_opens,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_open_option, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_compared, lemma_each, tells, true_when};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, second, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;
use crate::words::{Case, DatePart, Kind as To, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
use opentide_semantics::words::{Half, TextSide};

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
            reveal_strlit("timestamp.get_date");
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
pub(super) proof fn lemma_applied(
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
#[expect(clippy::manual_map, reason = "the proof reads both arms; a closure carries no contract")]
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

/// `cast`, which gives nothing where it fails; in seconds, where `seconds`
/// says so.
#[verus_spec(r =>
    ensures
        gives_applied(r, meaning::converted(to, in_units(seconds)), seq![of]),
)]
fn cast_to(of: Term, to: To, seconds: bool, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("cast", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("to", to);
    proof_decl! { let ghost t1 = called.formal(); }
    let r = if seconds {
        called.with("unit", "1s")
    } else {
        called
    };
    proof! {
        let f = meaning::converted(to, in_units(seconds));
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            names!();
            reveal_strlit("unit");
            reveal_strlit("1s");
            lemma_option(t0, "cast"@, json, "to"@, to.formal(), t1);
            if seconds {
                lemma_option(t1, "cast"@, json, "unit"@, formal::Json::Str("1s"@), r.formal());
                lemma_one_s();
            }
            let deep = lemma_called(r.formal(), "cast"@, json, x);
            reveal(form::function_form);
            reveal(form::cast_form);
            reveal(form::a_duration);
            to.lemma_reads();
            assert(to.formal() is Str) by {
                match to {
                    To::Str => {},
                    To::Time => {},
                    To::Int => {},
                    _ => {},
                }
            }
            assert(opentide_semantics::canonical::get(r.formal(), "on_fail"@) is None);
            assert(!seconds ==> opentide_semantics::canonical::get(r.formal(), "unit"@) is None);
            assert(opentide_semantics::canonical::get(r.formal(), "fraction"@) is None);
        }
        lemma_gives_applied(r, f, given);
        assert(given =~= seq![first]);
    }
    r
}

verus! {

/// The unit of a time or a number written in seconds.
pub open spec fn in_units(seconds: bool) -> Option<int> {
    if seconds {
        Some(1_000_000_000int)
    } else {
        None
    }
}

/// `1s` is a second.
proof fn lemma_one_s()
    ensures
        opentide_semantics::text::read_duration("1s"@) == Some(1_000_000_000int),
{
    lemma_length(1_000_000_000);
    reveal_strlit("1s");
    reveal_strlit("d");
    reveal_strlit("h");
    reveal_strlit("m");
    reveal_strlit("s");
    reveal_strlit("ms");
    reveal_strlit("us");
    reveal_strlit("ns");
    let n = 1_000_000_000int;
    let units = opentide_semantics::text::units();
    let parts = |i: nat| opentide_semantics::text::in_units(n, i);
    assert(opentide_semantics::text::int_text(1) =~= "1"@) by {
        reveal_strlit("1");
        reveal_with_fuel(opentide_semantics::text::decimal, 2);
    }
    assert(parts(3) =~= "1s"@) by {
        reveal_strlit("1");
        assert(units[3] == ("s"@, 1_000_000_000int));
        assert(n / 1_000_000_000 == 1 && n % 1_000_000_000 == 0);
        assert(opentide_semantics::text::in_units(0, 4) =~= Seq::empty()) by {
            reveal_with_fuel(opentide_semantics::text::in_units, 5);
        }
    }
    assert(parts(2) == parts(3)) by {
        assert(units[2] == ("m"@, 60_000_000_000int));
        assert(n / 60_000_000_000 == 0 && n % 60_000_000_000 == n);
    }
    assert(parts(1) == parts(2)) by {
        assert(units[1] == ("h"@, 3_600_000_000_000int));
        assert(n / 3_600_000_000_000 == 0 && n % 3_600_000_000_000 == n);
    }
    assert(parts(0) == parts(1)) by {
        assert(units[0] == ("d"@, 86_400_000_000_000int));
        assert(n / 86_400_000_000_000 == 0 && n % 86_400_000_000_000 == n);
    }
    assert(opentide_semantics::text::duration_text(n) == parts(0));
}

/// A format of letters that `strftime` and GoogleSQL read alike is one
/// `format_time` takes.
proof fn lemma_plain_is_format(format: Text)
    requires
        meaning::plain_format(format),
    ensures
        dated::pieces(format) is Some,
    decreases format.len(),
{
    reveal_strlit("aAbBdeFHIjmMpRSTuUwWyY%");
    reveal_with_fuel(dated::pieces, 2);
    if format.len() == 0 {
    } else if format[0] != '%' {
        assert(format.drop_first() =~= format.skip(1));
        lemma_plain_is_format(format.skip(1));
    } else {
        let letters = "aAbBdeFHIjmMpRSTuUwWyY%"@;
        let c = format[1];
        let i = choose|i: int| 0 <= i < letters.len() && letters[i] == c;
        assert(letters.len() == 23);
        assert(c == 'a' || c == 'A' || c == 'b' || c == 'B' || c == 'd' || c == 'e' || c == 'F' || c
            == 'H' || c == 'I' || c == 'j' || c == 'm' || c == 'M' || c == 'p' || c == 'R' || c
            == 'S' || c == 'T' || c == 'u' || c == 'U' || c == 'w' || c == 'W' || c == 'y' || c
            == 'Y' || c == '%');
        assert(format.skip(1)[0] == c);
        assert(dated::lettered(format.skip(1)) matches Some((_, many)) && many == 1);
        lemma_plain_is_format(format.skip(2));
    }
}

/// The formats this module writes.
proof fn lemma_formats()
    ensures
        dated::is_format("%Y-%m-%d"@),
        dated::is_format("%U"@),
        dated::is_format("%F"@),
        dated::is_format("%Y"@),
        dated::is_format("%F %T"@),
        dated::is_format("%F %H:%M"@),
        dated::is_format("%F %H"@),
        dated::is_format("%Y-%m"@),
        "%Y-%m-%d"@.len() > 0,
        "%U"@.len() > 0,
        "%F"@.len() > 0,
        "%Y"@.len() > 0,
        "%F %T"@.len() > 0,
        "%F %H:%M"@.len() > 0,
        "%F %H"@.len() > 0,
        "%Y-%m"@.len() > 0,
{
    reveal(dated::is_format);
    reveal_strlit("aAbBdeFHIjmMpRSTuUwWyY%");
    reveal_strlit("%Y-%m-%d");
    reveal_strlit("%U");
    reveal_strlit("%F");
    reveal_strlit("%Y");
    reveal_strlit("%F %T");
    reveal_strlit("%F %H:%M");
    reveal_strlit("%F %H");
    reveal_strlit("%Y-%m");
    lemma_plain("%Y-%m-%d"@);
    lemma_plain("%U"@);
    lemma_plain("%F"@);
    lemma_plain("%Y"@);
    lemma_plain("%F %T"@);
    lemma_plain("%F %H:%M"@);
    lemma_plain("%F %H"@);
    lemma_plain("%Y-%m"@);
}

/// A format whose every `%` stands before `F`, `H`, `M`, `T`, `U`, `Y`, `d` or
/// `m` is one that both read alike.
proof fn lemma_plain(format: Text)
    requires
        forall|i: int|
            0 <= i < format.len() && #[trigger] format[i] == '%' ==> i + 1 < format.len() && ({
                let c = format[i + 1];
                c == 'F' || c == 'H' || c == 'M' || c == 'T' || c == 'U' || c == 'Y' || c == 'd'
                    || c == 'm'
            }),
    ensures
        meaning::plain_format(format),
        dated::pieces(format) is Some,
    decreases format.len(),
{
    lemma_plain_shown(format);
    lemma_plain_is_format(format);
}

proof fn lemma_plain_shown(format: Text)
    requires
        forall|i: int|
            0 <= i < format.len() && #[trigger] format[i] == '%' ==> i + 1 < format.len() && ({
                let c = format[i + 1];
                c == 'F' || c == 'H' || c == 'M' || c == 'T' || c == 'U' || c == 'Y' || c == 'd'
                    || c == 'm'
            }),
    ensures
        meaning::plain_format(format),
    decreases format.len(),
{
    let letters = "aAbBdeFHIjmMpRSTuUwWyY%"@;
    reveal_strlit("aAbBdeFHIjmMpRSTuUwWyY%");
    if format.len() == 0 {
    } else if format[0] != '%' {
        let rest = format.drop_first();
        assert forall|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == '%' implies i + 1
            < rest.len() && ({
            let c = rest[i + 1];
            c == 'F' || c == 'H' || c == 'M' || c == 'T' || c == 'U' || c == 'Y' || c == 'd' || c
                == 'm'
        }) by {
            assert(format[i + 1] == rest[i]);
        }
        lemma_plain_shown(rest);
    } else {
        let c = format[1];
        assert(letters.contains(c)) by {
            assert(letters[6] == 'F' && letters[7] == 'H' && letters[11] == 'M' && letters[15]
                == 'T' && letters[17] == 'U' && letters[21] == 'Y' && letters[4] == 'd'
                && letters[10] == 'm');
        }
        let rest = format.skip(2);
        assert forall|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == '%' implies i + 1
            < rest.len() && ({
            let c = rest[i + 1];
            c == 'F' || c == 'H' || c == 'M' || c == 'T' || c == 'U' || c == 'Y' || c == 'd' || c
                == 'm'
        }) by {
            assert(format[i + 2] == rest[i]);
        }
        lemma_plain_shown(rest);
    }
}

} // verus!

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
    let cast = cast_to(of, To::Str, false, place);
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
        cast_to(value, To::Str, false, place)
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
/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(super) fn characters(of: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ =~= of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        out.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a text has a character.
#[verus_spec(r =>
    ensures
        r == of@.contains(wanted),
)]
pub(super) fn has(of: &str, wanted: char) -> bool {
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

/// Whether a value is there and is not `against`.
pub open spec fn differs(q: meaning::Asked, v: Value, against: Value) -> bool {
    !(v is Missing) && !meaning::equals(q, said::Case::Exact, v, against)
}

/// Whether `strings.coalesce` stops at a value: it is there and is not `""`.
pub open spec fn filled(q: meaning::Asked, v: Value) -> bool {
    differs(q, v, Value::Str(Seq::empty()))
}

/// `x != against` written as a test holds just where [`differs`] says.
proof fn lemma_differs(q: meaning::Asked, t: means::Test, v: Value, against: Value)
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
        !(against is List),
        !(against is Missing),
    ensures
        (test(q.world.env, q.world.module.tokenizers, t, v, seq![against]) is True) == differs(
            q,
            v,
            against,
        ),
{
    reveal(test);
    let e = q.world.env;
    let values = seq![against];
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

/// The reading of `x != y` as [`unequal`] writes it.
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
/// `of != against`, at its place.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, v: Value, u: Value|
            #![trigger worth(q.world, of, at, v), worth(q.world, against, at, u)]
            worth(q.world, of, at, v) && worth(q.world, against, at, u) && !(v is List) && !(u is List)
                && !(u is Missing) ==> true_when(q.world, r, at, differs(q, v, u)),
)]
fn unequal(of: Term, against: Term, place: ByteSpan) -> Predicate {
    proof_decl! { let ghost (first_term, other_term) = (of, against); }
    let values = vec![against];
    proof_decl! { let ghost given = values@; }
    let test = Predicate::test(of, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost t0 = test.formal(); }
    let negated = test.negated();
    proof_decl! { let ghost t1 = negated.formal(); }
    let r = negated.at(place, &[]);
    proof! {
        assert(given =~= seq![other_term]);
        assert forall|q: meaning::Asked, at: Scope, v: Value, u: Value|
            #![trigger worth(q.world, first_term, at, v), worth(q.world, other_term, at, u)]
            worth(q.world, first_term, at, v) && worth(q.world, other_term, at, u) && !(v is List) && !(u is List)
                && !(u is Missing) implies true_when(q.world, r, at, differs(q, v, u)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(q.world, p, at, differs(q, v, u)) by {
                lemma_dressed(r.formal(), t1, p);
                lemma_ne_reading(t0, t1, first_term, other_term, p);
                let t = p->Test_0;
                assert(gives(q.world, t.test, at, v));
                assert(gives(q.world, t.values[0], at, u));
                lemma_differs_tells(q, t, at, v, u);
            }
        }
    }
    r
}

verus! {

/// Such a test tells whether a value differs from the one it is given.
proof fn lemma_differs_tells(q: meaning::Asked, t: means::Test, at: Scope, v: Value, against: Value)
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
        !(against is List),
        !(against is Missing),
        t.values.len() == 1,
        gives(q.world, t.test, at, v),
        gives(q.world, t.values[0], at, against),
    ensures
        tells(q.world, means::Predicate::Test(t), at, differs(q, v, against)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Test(t);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        q.world,
        p,
        here,
    ) matches Ok(u) && (u is True <==> differs(q, v, against))) by {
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
        assert(values matches Ok(of) && of =~= seq![against]);
        lemma_differs(q, t, v, against);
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
        let empty = text_at("", place);
        proof_decl! { let ghost nothing = empty; }
        let test = unequal(same, empty, place);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: meaning::Asked, at: Scope, v: Value|
                worth(q.world, value, at, v) && !(v is List) implies #[trigger] true_when(q.world, test, at, filled(q, v)) by {
                assert(worth(q.world, again, at, v));
                assert(worth(q.world, nothing, at, Value::Str(Seq::empty())));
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

// ---- Times --------------------------------------------------------------------
/// A whole number, at its place.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(of as int)),
)]
fn int_at(of: i64, place: ByteSpan) -> Term {
    let first = Term::constant(Constant::Int(of));
    proof_decl! { let ghost bare = first; }
    let r = first.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(of as int)) by {
            lemma_constant_worth(w, Constant::Int(of), bare, at);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(w, x, at, Value::Int(of as int)) by {
                lemma_dressed_term(r.formal(), bare.formal(), x);
            }
        }
    }
    r
}

/// A length of one day, at its place.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Duration(86_400_000_000_000int)),
)]
fn day_at(place: ByteSpan) -> Term {
    let day = Duration::seconds(86_400);
    let first = Term::constant(Constant::Duration(day));
    proof_decl! { let ghost bare = first; }
    let r = first.at(place, &[]);
    proof! {
        let v = Value::Duration(86_400_000_000_000int);
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, v) by {
            lemma_constant_worth(w, Constant::Duration(day), bare, at);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(w, x, at, v) by {
                lemma_dressed_term(r.formal(), bare.formal(), x);
            }
        }
    }
    r
}

/// What is left of a division, rounded towards zero.
#[verus_spec(r =>
    ensures
        gives_applied(r, remainder(), seq![of, by]),
)]
fn modulo(of: Term, by: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost (first, second_term) = (of, by); }
    let args = vec![of, by];
    proof_decl! { let ghost given = args@; }
    let called = call_of("modulo", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let r = called.with("result", "truncate");
    proof! {
        let f = remainder();
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            names!();
            reveal_strlit("modulo");
            reveal_strlit("result");
            reveal_strlit("truncate");
            reveal_strlit("floor");
            lemma_option(t0, "modulo"@, json, "result"@, formal::Json::Str("truncate"@), r.formal());
            let deep = lemma_called(r.formal(), "modulo"@, json, x);
            reveal(form::function_form);
            reveal(form::modulo_form);
            opentide_semantics::alike::lemma_word(said::Whole::Truncate, formal::Json::Str("truncate"@));
        }
        lemma_gives_applied(r, f, given);
        assert(given =~= seq![first, second_term]);
    }
    r
}

/// A part of a time.
#[verus_spec(r =>
    ensures
        zone@.len() > 0 ==> gives_applied(
            r,
            means::Function::DatePart { part, zone: means::Choice::Set(zone@) },
            seq![of],
        ),
)]
fn date_part(of: Term, part: DatePart, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("date_part", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("part", part);
    proof_decl! { let ghost t1 = called.formal(); }
    let r = called.with("zone", zone);
    proof! {
        if zone@.len() > 0 {
            let f = means::Function::DatePart { part, zone: means::Choice::Set(zone@) };
            let json = each(given);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                names!();
                reveal_strlit("date_part");
                reveal_strlit("part");
                reveal_strlit("zone");
                lemma_option(t0, "date_part"@, json, "part"@, part.formal(), t1);
                lemma_option(t1, "date_part"@, json, "zone"@, formal::Json::Str(zone@), r.formal());
                let deep = lemma_called(r.formal(), "date_part"@, json, x);
                reveal(form::function_form);
                reveal(form::date_part_form);
                part.lemma_reads();
            }
            lemma_gives_applied(r, f, given);
            assert(given =~= seq![first]);
        }
    }
    r
}

/// A time as text.
#[verus_spec(r =>
    ensures
        zone@.len() > 0 && format@.len() > 0 && dated::is_format(format@) ==> gives_applied(
            r,
            means::Function::FormatTime { format: format@, zone: means::Choice::Set(zone@) },
            seq![of],
        ),
)]
fn format_time(of: Term, format: &str, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("format_time", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("format", format);
    proof_decl! { let ghost t1 = called.formal(); }
    let r = called.with("zone", zone);
    proof! {
        if zone@.len() > 0 && format@.len() > 0 && dated::is_format(format@) {
            let f = means::Function::FormatTime { format: format@, zone: means::Choice::Set(zone@) };
            let json = each(given);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                names!();
                reveal_strlit("format_time");
                reveal_strlit("format");
                reveal_strlit("zone");
                lemma_option(t0, "format_time"@, json, "format"@, formal::Json::Str(format@), t1);
                lemma_option(t1, "format_time"@, json, "zone"@, formal::Json::Str(zone@), r.formal());
                let deep = lemma_called(r.formal(), "format_time"@, json, x);
                reveal(form::function_form);
                reveal(form::format_time_form);
            }
            lemma_gives_applied(r, f, given);
            assert(given =~= seq![first]);
        }
    }
    r
}

verus! {

/// `%`, as YARA-L and GoogleSQL have it.
pub open spec fn remainder() -> means::Function {
    means::Function::Modulo { result: means::Choice::Set(said::Whole::Truncate) }
}

/// Where the zone of a time is written among the arguments.
pub open spec fn zone_at(name: Text) -> int {
    if name == "timestamp.get_timestamp"@ {
        2
    } else {
        1
    }
}

/// Whether a name is one of those [`meaning::of_time`] speaks of.
pub open spec fn of_times(name: Text) -> bool {
    ||| name == "timestamp.get_date"@
    ||| name == "timestamp.get_day_of_week"@
    ||| name == "timestamp.get_hour"@
    ||| name == "timestamp.get_minute"@
    ||| name == "timestamp.get_week"@
    ||| name == "timestamp.get_timestamp"@
}

/// Whether the zone of a call, written behind `at` arguments, is `zone` to the
/// module.
pub open spec fn in_zone(c: Call, at: int, zone: Text) -> bool {
    if c.args@.len() > at {
        &&& c.args@[at].value is Some
        &&& meaning::literal_text(c.args@[at].value->Some_0) matches Some(written) && meaning::zone(
            written,
        ) == Some(zone)
    } else {
        zone == "UTC"@
    }
}

/// Whether the format of `timestamp.get_timestamp` is `format`.
pub open spec fn in_format(c: Call, format: Text) -> bool {
    if c.args@.len() > 1 {
        c.args@[1].value is Some && meaning::literal_text(c.args@[1].value->Some_0) == Some(format)
    } else {
        format == "%F %T"@
    }
}

} // verus!
/// The seconds of a time function, its format where it has one, and its zone.
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] stand(c, args@) && of_times(name@) && c.name@ == name@ ==> match r {
            Some((of, format, zone)) => c.args@.len() <= zone_at(name@) + 1 ==> {
                &&& c.args@.len() >= 1 && c.args@[0].value == Some(*of)
                &&& in_zone(c, zone_at(name@), zone@) && zone@.len() > 0
                &&& name@ == "timestamp.get_timestamp"@ ==> (format matches Some(f) && in_format(c, f@))
            },
            None => forall|q: meaning::Asked, given: Seq<Value>, otherwise: Value|
                #[trigger] meaning::of_time(q, name@, c.args@, given, otherwise) == otherwise,
        },
)]
#[expect(clippy::manual_map, reason = "the proof reads both arms; a closure carries no contract")]
pub(super) fn time_form<'a>(
    name: &str,
    args: &Arguments<'a>,
) -> Option<(&'a Part, Option<String>, String)> {
    let stamped = name == "timestamp.get_timestamp";
    let at = if stamped { 2 } else { 1 };
    let r = if args.is_empty() {
        None
    } else {
        let format = if !stamped {
            Some(None)
        } else if args.len() > 1 {
            match string_of(args[1].1) {
                Some(format) => Some(Some(format)),
                None => None,
            }
        } else {
            Some(Some("%F %T".to_owned()))
        };
        let zone = if args.len() > at {
            match string_of(args[at].1) {
                Some(written) => zone_of(&written),
                None => None,
            }
        } else {
            Some("UTC".to_owned())
        };
        match (format, zone) {
            (Some(format), Some(zone)) => Some((args[0].1, format, zone)),
            _ => None,
        }
    };
    proof! {
        assert forall|c: Call| #[trigger] stand(c, args@) && of_times(name@) && c.name@ == name@ implies match r {
            Some((of, format, zone)) => c.args@.len() <= zone_at(name@) + 1 ==> {
                &&& c.args@.len() >= 1 && c.args@[0].value == Some(*of)
                &&& in_zone(c, zone_at(name@), zone@) && zone@.len() > 0
                &&& name@ == "timestamp.get_timestamp"@ ==> (format matches Some(f) && in_format(c, f@))
            },
            None => forall|q: meaning::Asked, given: Seq<Value>, otherwise: Value|
                #[trigger] meaning::of_time(q, name@, c.args@, given, otherwise) == otherwise,
        } by {
            reveal_strlit("UTC");
            if args@.len() >= 1 {
                assert(c.args@[0].value == Some(*args@[0].1));
            }
            if args@.len() > 1 {
                assert(c.args@[1].value == Some(*args@[1].1));
            }
            if args@.len() > 2 {
                assert(c.args@[2].value == Some(*args@[2].1));
            }
        }
    }
    r
}

verus! {

/// A part of a time.
pub open spec fn part_of(e: Env, part: said::DatePart, zone: Text, time: Value) -> Value {
    meaning::applied(
        e,
        means::Function::DatePart { part, zone: means::Choice::Set(zone) },
        seq![time],
    )
}

/// A time as text.
pub open spec fn written_of(e: Env, format: Text, zone: Text, time: Value) -> Value {
    meaning::applied(
        e,
        means::Function::FormatTime { format, zone: means::Choice::Set(zone) },
        seq![time],
    )
}

/// How many days after a Sunday a time is.
pub open spec fn after_sunday(e: Env, zone: Text, time: Value) -> Value {
    meaning::applied(
        e,
        remainder(),
        seq![part_of(e, said::DatePart::Weekday, zone, time), Value::Int(7)],
    )
}

/// The text of the day that the week of a time starts on.
pub open spec fn week_start(e: Env, zone: Text, time: Value) -> Value {
    let day = Value::Duration(86_400int * 1_000_000_000int);
    let back = meaning::applied(
        e,
        means::Function::Multiply,
        seq![after_sunday(e, zone, time), day],
    );
    written_of(e, "%F"@, zone, meaning::applied(e, means::Function::Subtract, seq![time, back]))
}

/// What a time function gives for a time, as [`meaning::of_time`] has it; none
/// where it says nothing.
pub open spec fn shown_of(
    e: Env,
    name: Text,
    format: Option<Text>,
    zone: Text,
    time: Value,
) -> Option<Value> {
    if name == "timestamp.get_date"@ {
        Some(written_of(e, "%Y-%m-%d"@, zone, time))
    } else if name == "timestamp.get_hour"@ {
        Some(part_of(e, said::DatePart::Hour, zone, time))
    } else if name == "timestamp.get_minute"@ {
        Some(part_of(e, said::DatePart::Minute, zone, time))
    } else if name == "timestamp.get_day_of_week"@ {
        Some(
            meaning::applied(
                e,
                means::Function::Add,
                seq![after_sunday(e, zone, time), Value::Int(1)],
            ),
        )
    } else if name == "timestamp.get_week"@ {
        Some(
            meaning::applied(
                e,
                meaning::converted(said::Kind::Int, None),
                seq![written_of(e, "%U"@, zone, time)],
            ),
        )
    } else if format is None {
        None
    } else {
        let f = format->Some_0;
        if f == "DATE"@ {
            Some(written_of(e, "%F"@, zone, time))
        } else if f == "YEAR"@ {
            Some(written_of(e, "%Y"@, zone, time))
        } else if f == "SECOND"@ {
            Some(written_of(e, "%F %T"@, zone, time))
        } else if f == "MINUTE"@ {
            Some(written_of(e, "%F %H:%M"@, zone, time))
        } else if f == "HOUR"@ {
            Some(written_of(e, "%F %H"@, zone, time))
        } else if f == "MONTH"@ {
            Some(written_of(e, "%Y-%m"@, zone, time))
        } else if f == "WEEK"@ && meaning::weeks_in(zone) {
            Some(week_start(e, zone, time))
        } else if f != "WEEK"@ && meaning::plain_format(f) {
            Some(written_of(e, f, zone, time))
        } else {
            None
        }
    }
}

} // verus!
/// How many days after a Sunday a time is: Sunday is 1 to YARA-L, and Monday is
/// 1 to the core.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, time, at, t) ==> worth(w, r, at, after_sunday(w.env, zone@, t)),
)]
fn days_after_sunday(time: Term, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = time; }
    let day = date_part(time, DatePart::Weekday, zone, place);
    proof_decl! { let ghost day_term = day; }
    let seven = int_at(7, place);
    proof_decl! { let ghost seven_term = seven; }
    let r = modulo(day, seven, place);
    proof! {
        assert forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies worth(w, r, at, after_sunday(w.env, zone@, t)) by {
            assert(all_worth(w, seq![first], at, seq![t]));
            let part = part_of(w.env, said::DatePart::Weekday, zone@, t);
            assert(worth(w, day_term, at, part));
            assert(worth(w, seven_term, at, Value::Int(7)));
            assert(all_worth(w, seq![day_term, seven_term], at, seq![part, Value::Int(7)]));
        }
    }
    r
}

/// The day of the week, from 1 for Sunday.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, time, at, t) ==> worth(
                w,
                r,
                at,
                meaning::applied(w.env, means::Function::Add, seq![after_sunday(w.env, zone@, t), Value::Int(1)]),
            ),
)]
fn day_of_week(time: Term, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = time; }
    let after = days_after_sunday(time, zone, place);
    proof_decl! { let ghost after_term = after; }
    let one = int_at(1, place);
    proof_decl! { let ghost one_term = one; }
    let args = vec![after, one];
    proof_decl! { let ghost added = args@; }
    let r = plain_of("add", args, place);
    proof! {
        assert forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies worth(
                w,
                r,
                at,
                meaning::applied(w.env, means::Function::Add, seq![after_sunday(w.env, zone@, t), Value::Int(1)]),
            ) by {
            reveal_strlit("add");
            let back = after_sunday(w.env, zone@, t);
            assert(worth(w, after_term, at, back));
            assert(worth(w, one_term, at, Value::Int(1)));
            assert(added =~= seq![after_term, one_term]);
            assert(all_worth(w, added, at, seq![back, Value::Int(1)]));
            assert(plain_call("add"@, means::Function::Add));
        }
    }
    r
}

/// The Sunday that the week of a time starts on, by the zone's own calendar.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, time, at, t) ==> worth(w, r, at, week_start(w.env, zone@, t)),
)]
fn week_of(time: Term, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = time; }
    let same = time.again();
    proof_decl! { let ghost second_term = same; }
    let days = days_after_sunday(same, zone, place);
    proof_decl! { let ghost days_term = days; }
    let day = day_at(place);
    proof_decl! { let ghost day_term = day; }
    let args = vec![days, day];
    proof_decl! { let ghost multiplied = args@; }
    let whole_days = plain_of("multiply", args, place);
    proof_decl! { let ghost whole_term = whole_days; }
    let args = vec![time, whole_days];
    proof_decl! { let ghost subtracted = args@; }
    let start = plain_of("subtract", args, place);
    proof_decl! { let ghost start_term = start; }
    let r = format_time(start, "%F", zone, place);
    proof! {
        assert forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies worth(w, r, at, week_start(w.env, zone@, t)) by {
            reveal_strlit("multiply");
            reveal_strlit("subtract");
            lemma_formats();
            assert(worth(w, second_term, at, t));
            let after = after_sunday(w.env, zone@, t);
            assert(worth(w, days_term, at, after));
            let length = Value::Duration(86_400int * 1_000_000_000int);
            assert(worth(w, day_term, at, length));
            assert(multiplied =~= seq![days_term, day_term]);
            assert(all_worth(w, multiplied, at, seq![after, length]));
            assert(plain_call("multiply"@, means::Function::Multiply));
            let back = meaning::applied(w.env, means::Function::Multiply, seq![after, length]);
            assert(worth(w, whole_term, at, back));
            assert(subtracted =~= seq![first, whole_term]);
            assert(all_worth(w, subtracted, at, seq![t, back]));
            assert(plain_call("subtract"@, means::Function::Subtract));
            let from = meaning::applied(w.env, means::Function::Subtract, seq![t, back]);
            assert(worth(w, start_term, at, from));
            assert(all_worth(w, seq![start_term], at, seq![from]));
        }
    }
    r
}

/// The week of the year: weeks begin on Sunday, and days before the first are in
/// week 0.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, time, at, t) ==> worth(
                w,
                r,
                at,
                meaning::applied(w.env, meaning::converted(said::Kind::Int, None), seq![written_of(w.env, "%U"@, zone@, t)]),
            ),
)]
fn week_number(time: Term, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = time; }
    let written = format_time(time, "%U", zone, place);
    proof_decl! { let ghost written_term = written; }
    let r = cast_to(written, To::Int, false, place);
    proof! {
        assert forall|w: World, at: Scope, t: Value|
            zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies worth(
                w,
                r,
                at,
                meaning::applied(w.env, meaning::converted(said::Kind::Int, None), seq![written_of(w.env, "%U"@, zone@, t)]),
            ) by {
            lemma_formats();
            assert(all_worth(w, seq![first], at, seq![t]));
            let text = written_of(w.env, "%U"@, zone@, t);
            assert(worth(w, written_term, at, text));
            assert(all_worth(w, seq![written_term], at, seq![text]));
        }
    }
    r
}

/// What a time function makes of a time.
#[verus_spec(r =>
    ensures
        zone@.len() > 0 && (format matches Some(f) ==> f@.len() > 0) ==> match r {
            Some(made) => forall|w: World, at: Scope, t: Value|
                #[trigger] worth(w, time, at, t) ==> (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, made, at, v)),
            None => forall|e: Env, t: Value| #[trigger] shown_of(e, name@, format_text(format), zone@, t) is None,
        },
)]
#[expect(clippy::too_many_lines, reason = "one arm for each kind of format")]
fn shown(
    name: &str,
    time: Term,
    format: Option<&str>,
    zone: &str,
    place: ByteSpan,
) -> Option<Term> {
    proof_decl! { let ghost first = time; }
    proof! { lemma_formats(); }
    if name == "timestamp.get_date" {
        let r = format_time(time, "%Y-%m-%d", zone, place);
        proof! {
            assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                names!();
                assert(all_worth(w, seq![first], at, seq![t]));
            }
        }
        Some(r)
    } else if name == "timestamp.get_hour" {
        let r = date_part(time, DatePart::Hour, zone, place);
        proof! {
            assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                names!();
                assert(all_worth(w, seq![first], at, seq![t]));
            }
        }
        Some(r)
    } else if name == "timestamp.get_minute" {
        let r = date_part(time, DatePart::Minute, zone, place);
        proof! {
            assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                names!();
                assert(all_worth(w, seq![first], at, seq![t]));
            }
        }
        Some(r)
    } else if name == "timestamp.get_day_of_week" {
        let r = day_of_week(time, zone, place);
        proof! {
            assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                names!();
            }
        }
        Some(r)
    } else if name == "timestamp.get_week" {
        let r = week_number(time, zone, place);
        proof! {
            assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                names!();
            }
        }
        Some(r)
    } else {
        proof! {
            names!();
            reveal_strlit("DATE");
            reveal_strlit("YEAR");
            reveal_strlit("SECOND");
            reveal_strlit("MINUTE");
            reveal_strlit("HOUR");
            reveal_strlit("MONTH");
            reveal_strlit("WEEK");
        }
        let format_name = format?;
        let fixed = if format_name == "DATE" {
            Some("%F")
        } else if format_name == "YEAR" {
            Some("%Y")
        } else if format_name == "SECOND" {
            Some("%F %T")
        } else if format_name == "MINUTE" {
            Some("%F %H:%M")
        } else if format_name == "HOUR" {
            Some("%F %H")
        } else if format_name == "MONTH" {
            Some("%Y-%m")
        } else {
            None
        };
        if let Some(written) = fixed {
            let r = format_time(time, written, zone, place);
            proof! {
                assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                    assert(all_worth(w, seq![first], at, seq![t]));
                }
            }
            Some(r)
        } else if format_name == "WEEK" {
            // The Sunday its week starts on, by the zone's own calendar.
            if weeks(zone) {
                let r = week_of(time, zone, place);
                proof! {
                    assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                        names!();
                        reveal_strlit("DATE");
                        reveal_strlit("YEAR");
                        reveal_strlit("SECOND");
                        reveal_strlit("MINUTE");
                        reveal_strlit("HOUR");
                        reveal_strlit("MONTH");
                        reveal_strlit("WEEK");
                        assert(shown_of(w.env, name@, format_text(format), zone@, t) == Some(week_start(w.env, zone@, t)));
                        assert(worth(w, r, at, week_start(w.env, zone@, t)));
                    }
                }
                Some(r)
            } else {
                None
            }
        } else if plain_format(format_name) {
            let r = format_time(time, format_name, zone, place);
            proof! {
                lemma_plain_is_format(format_name@);
                reveal(dated::is_format);
                assert forall|w: World, at: Scope, t: Value| zone@.len() > 0 && format_name@.len() > 0 && #[trigger] worth(w, first, at, t) implies (shown_of(w.env, name@, format_text(format), zone@, t) matches Some(v) && worth(w, r, at, v)) by {
                    names!();
                    reveal_strlit("DATE");
                    reveal_strlit("YEAR");
                    reveal_strlit("SECOND");
                    reveal_strlit("MINUTE");
                    reveal_strlit("HOUR");
                    reveal_strlit("MONTH");
                    reveal_strlit("WEEK");
                    assert(all_worth(w, seq![first], at, seq![t]));
                    assert(shown_of(w.env, name@, format_text(format), zone@, t) == Some(written_of(w.env, format_name@, zone@, t)));
                    assert(worth(w, r, at, written_of(w.env, format_name@, zone@, t)));
                }
            }
            Some(r)
        } else {
            None
        }
    }
}

verus! {

/// The text of a format, where there is one.
pub open spec fn format_text(format: Option<&str>) -> Option<Text> {
    match format {
        Some(f) => Some(f@),
        None => None,
    }
}

/// [`meaning::of_time`] gives what [`shown_of`] says of the time its seconds
/// are.
proof fn lemma_of_time(
    q: meaning::Asked,
    c: Call,
    format: Option<Text>,
    zone: Text,
    given: Seq<Value>,
    otherwise: Value,
)
    requires
        of_times(c.name@),
        1 <= c.args@.len() <= zone_at(c.name@) + 1,
        given.len() == c.args@.len(),
        in_zone(c, zone_at(c.name@), zone),
        c.name@ == "timestamp.get_timestamp"@ ==> (format matches Some(f) && in_format(c, f)),
    ensures
        meaning::of_time(q, c.name@, c.args@, given, otherwise) == ({
            let time = meaning::applied(
                q.world.env,
                meaning::converted(said::Kind::Time, Some(1_000_000_000int)),
                seq![given[0]],
            );
            match shown_of(q.world.env, c.name@, format, zone, time) {
                Some(v) => v,
                None => otherwise,
            }
        }),
{
    names!();
    reveal_strlit("%F %T");
    reveal_strlit("UTC");
    reveal_strlit("DATE");
    reveal_strlit("YEAR");
    reveal_strlit("SECOND");
    reveal_strlit("MINUTE");
    reveal_strlit("HOUR");
    reveal_strlit("MONTH");
    reveal_strlit("WEEK");
}

} // verus!
/// The part, or the text, of a time given in seconds; none for a format that
/// GoogleSQL and `strftime` do not read alike, and for the week of a zone whose
/// calendar is not reckoned.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::of_time(q, c.name@, c.args@, given, otherwise)]
            of_times(name@) && c.name@ == name@ && 1 <= c.args@.len() <= zone_at(name@) + 1
                && given.len() == c.args@.len() && in_zone(c, zone_at(name@), zone@) && zone@.len() > 0
                && (name@ == "timestamp.get_timestamp"@ ==> (format matches Some(f) && in_format(c, f@) && f@.len() > 0))
                && (name@ != "timestamp.get_timestamp"@ ==> format is None)
                && worth(q.world, of, here, given[0])
                ==> match r {
                    Some(made) => worth(q.world, made, here, meaning::of_time(q, c.name@, c.args@, given, otherwise)),
                    None => meaning::of_time(q, c.name@, c.args@, given, otherwise) == otherwise,
                },
)]
pub(super) fn timed(
    name: &str,
    of: Term,
    format: Option<&str>,
    zone: &str,
    place: ByteSpan,
) -> Option<Term> {
    proof_decl! { let ghost first = of; }
    let time = cast_to(of, To::Time, true, place);
    proof_decl! { let ghost time_term = time; }
    let r = shown(name, time, format, zone, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::of_time(q, c.name@, c.args@, given, otherwise)]
            of_times(name@) && c.name@ == name@ && 1 <= c.args@.len() <= zone_at(name@) + 1
                && given.len() == c.args@.len() && in_zone(c, zone_at(name@), zone@) && zone@.len() > 0
                && (name@ == "timestamp.get_timestamp"@ ==> (format matches Some(f) && in_format(c, f@) && f@.len() > 0))
                && (name@ != "timestamp.get_timestamp"@ ==> format is None)
                && worth(q.world, first, here, given[0])
                implies match r {
                    Some(made) => worth(q.world, made, here, meaning::of_time(q, c.name@, c.args@, given, otherwise)),
                    None => meaning::of_time(q, c.name@, c.args@, given, otherwise) == otherwise,
                } by {
            let t = meaning::applied(q.world.env, meaning::converted(said::Kind::Time, Some(1_000_000_000int)), seq![given[0]]);
            assert(all_worth(q.world, seq![first], here, seq![given[0]]));
            assert(worth(q.world, time_term, here, t));
            lemma_of_time(q, c, format_text(format), zone@, given, otherwise);
        }
    }
    r
}

/// The argument that `timestamp.as_unix_seconds` reads, and its zone.
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] stand(c, args@) ==> match r {
            Some((of, zone)) => 1 <= c.args@.len() <= 2 && c.args@[0].value == Some(*of)
                && in_zone(c, 1, zone@) && zone@.len() > 0,
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "timestamp.as_unix_seconds"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        },
)]
#[expect(clippy::manual_map, reason = "the proof reads both arms; a closure carries no contract")]
pub(super) fn seconds_form<'a>(args: &Arguments<'a>) -> Option<(&'a Part, String)> {
    let r = if args.len() == 1 {
        Some((args[0].1, "UTC".to_owned()))
    } else if args.len() == 2 {
        let zone = match string_of(args[1].1) {
            Some(written) => zone_of(&written),
            None => None,
        };
        match zone {
            Some(zone) => Some((args[0].1, zone)),
            None => None,
        }
    } else {
        None
    };
    proof! {
        assert forall|c: Call| #[trigger] stand(c, args@) implies match r {
            Some((of, zone)) => 1 <= c.args@.len() <= 2 && c.args@[0].value == Some(*of)
                && in_zone(c, 1, zone@) && zone@.len() > 0,
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "timestamp.as_unix_seconds"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        } by {
            names!();
            reveal_strlit("UTC");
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

/// `timestamp.as_unix_seconds`: "timestamp is a string … The format needs to be
/// %F %T." What another text gives is open.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "timestamp.as_unix_seconds"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                && in_zone(c, 1, zone@) && zone@.len() > 0 && worth(q.world, of, here, given[0])
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn parsed(of: Term, zone: &str, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given_terms = args@; }
    let called = call_of("parse_time", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("format", "%Y-%m-%d %H:%M:%S");
    proof_decl! { let ghost t1 = called.formal(); }
    let time = called.with("zone", zone);
    proof_decl! { let ghost time_term = time; }
    let seconds = cast_to(time, To::Int, true, place);
    proof_decl! { let ghost seconds_term = seconds; }
    let why = unknown("bad_time");
    let bad = Term::any(&why);
    proof_decl! { let ghost bare = bad.formal(); }
    let bad = bad.at(place, &[]);
    proof_decl! { let ghost bad_term = bad; }
    let args = vec![seconds, bad];
    proof_decl! { let ghost last = args@; }
    let r = plain_of("coalesce", args, place);
    proof! {
        if zone@.len() > 0 {
            names!();
            reveal_strlit("parse_time");
            reveal_strlit("format");
            reveal_strlit("zone");
            reveal_strlit("coalesce");
            reveal_strlit("bad_time");
            reveal_strlit("yaral:");
            reveal_strlit("yaral:bad_time");
            assert(why.name() =~= "yaral:bad_time"@);
            let f = means::Function::ParseTime {
                format: "%Y-%m-%d %H:%M:%S"@,
                zone: means::Choice::Set(zone@),
                on_fail: means::Choice::Set(said::OnFail::Missing),
            };
            lemma_parse_format();
            let json = each(given_terms);
            assert forall|x: means::Term| #[trigger] says_term(time_term.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
                lemma_option(t0, "parse_time"@, json, "format"@, formal::Json::Str("%Y-%m-%d %H:%M:%S"@), t1);
                lemma_option(t1, "parse_time"@, json, "zone"@, formal::Json::Str(zone@), time_term.formal());
                let deep = lemma_called(time_term.formal(), "parse_time"@, json, x);
                reveal(form::function_form);
                reveal(form::parse_time_form);
                assert(opentide_semantics::canonical::get(time_term.formal(), "on_fail"@) is None);
            }
            lemma_gives_applied(time_term, f, given_terms);
            assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                c.name@ == "timestamp.as_unix_seconds"@ && 1 <= c.args@.len() <= 2 && given.len() == c.args@.len()
                    && in_zone(c, 1, zone@) && worth(q.world, first, here, given[0])
                    implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                let e = q.world.env;
                assert(given_terms =~= seq![first]);
                assert(all_worth(q.world, given_terms, here, seq![given[0]]));
                let read = meaning::applied(e, f, seq![given[0]]);
                assert(worth(q.world, time_term, here, read));
                assert(all_worth(q.world, seq![time_term], here, seq![read]));
                let count = meaning::seconds_of(e, read);
                assert(worth(q.world, seconds_term, here, count));
                let open = (e.opened)(why.name()).value;
                assert(worth(q.world, bad_term, here, open)) by {
                    assert forall|x: means::Term| #[trigger] says_term(bad_term.formal(), x) implies opentide_lower_gives(q.world, x, here, open) by {
                        lemma_dressed_term(bad_term.formal(), bare, x);
                        lemma_opened(q.world, x->Open_0, here);
                    }
                }
                assert(last =~= seq![seconds_term, bad_term]);
                assert(all_worth(q.world, last, here, seq![count, open]));
                let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
                assert(plain_call("coalesce"@, coalesce));
                assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(e, coalesce, seq![count, open]));
            }
        }
    }
    r
}

verus! {

/// An open value of any kind is what the environment gives it.
proof fn lemma_opened(w: World, open: means::Open<means::Term>, at: Scope)
    requires
        open.candidates is None,
    ensures
        opentide_lower_gives(w, means::Term::Open(open), at, (w.env.opened)(open.id).value),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(
        w,
        means::Term::Open(open),
        here,
    ) matches Ok(u) && u == (w.env.opened)(open.id).value) by {
        lemma_open_value(w, open, here);
    }
}

/// The format that `timestamp.as_unix_seconds` reads is one `parse_time` takes.
proof fn lemma_parse_format()
    ensures
        dated::is_read_format("%Y-%m-%d %H:%M:%S"@),
        "%Y-%m-%d %H:%M:%S"@.len() > 0,
{
    reveal(dated::is_read_format);
    reveal_strlit("%Y-%m-%d %H:%M:%S");
    let f = "%Y-%m-%d %H:%M:%S"@;
    reveal_with_fuel(dated::pieces, 12);
    assert(dated::pieces(f) matches Some(ps) && forall|i: int|
        0 <= i < ps.len() ==> dated::is_read(#[trigger] ps[i]));
}

} // verus!

// ---- `arrays.length` ----------------------------------------------------------
/// `arrays.length` of a list that stands on no repeated path: "Returns the
/// number of repeated field elements"; of nothing, zero.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.length"@ && c.args@.len() == 1 && given.len() == 1
                && !along(q, c) && worth(q.world, of, here, given[0])
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn length(of: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given_terms = args@; }
    let size = plain_of("size", args, place);
    proof_decl! { let ghost size_term = size; }
    let zero = int_at(0, place);
    proof_decl! { let ghost zero_term = zero; }
    let args = vec![size, zero];
    proof_decl! { let ghost last = args@; }
    let r = plain_of("coalesce", args, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.length"@ && c.args@.len() == 1 && given.len() == 1
                && !along(q, c) && worth(q.world, first, here, given[0])
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("size");
            reveal_strlit("coalesce");
            let e = q.world.env;
            assert(given_terms =~= seq![first]);
            assert(all_worth(q.world, given_terms, here, seq![given[0]]));
            assert(plain_call("size"@, means::Function::Size));
            let count = meaning::applied(e, means::Function::Size, seq![given[0]]);
            assert(worth(q.world, size_term, here, count));
            assert(worth(q.world, zero_term, here, Value::Int(0)));
            assert(last =~= seq![size_term, zero_term]);
            assert(all_worth(q.world, last, here, seq![count, Value::Int(0)]));
            let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
            assert(plain_call("coalesce"@, coalesce));
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(e, coalesce, seq![count, Value::Int(0)]));
        }
    }
    r
}

verus! {

/// Whether the argument of `arrays.length` is a field with a repeated field on
/// its path, whose elements are counted by themselves.
pub open spec fn along(q: meaning::Asked, c: Call) -> bool {
    let of = c.args@[0].value->Some_0.is;
    meaning::as_field(of) is Some && !meaning::unnamed(q, meaning::as_field(of)->Some_0) && exists|
        i: int,
    | #[trigger]
        meaning::repeats_at(meaning::path_of(meaning::as_field(of)->Some_0).steps, i)
}

} // verus!

// ---- `math.round` -------------------------------------------------------------
/// A term at its place is worth what it was before.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, v),
)]
fn put_at(of: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let r = of.at(place, &[]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, first, at, v) implies worth(w, r, at, v) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(w, x, at, v) by {
                lemma_dressed_term(r.formal(), first.formal(), x);
            }
        }
    }
    r
}

/// A float, at its place.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Real(of.to_bits_spec())),
)]
fn real_at(of: f64, place: ByteSpan) -> Term {
    let first = Term::constant(Constant::Real(of));
    proof_decl! { let ghost bare = first; }
    let r = put_at(first, place);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Real(of.to_bits_spec())) by {
            lemma_constant_worth(w, Constant::Real(of), bare, at);
        }
    }
    r
}

/// A whole number of what a number is, cut towards zero.
#[verus_spec(r =>
    ensures
        gives_applied(r, meaning::converted(said::Kind::Int, None), seq![of]),
)]
fn cut_to_int(of: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("cast", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("to", "int");
    proof_decl! { let ghost t1 = called.formal(); }
    let r = called.with("fraction", "cut");
    proof! {
        let f = meaning::converted(said::Kind::Int, None);
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            names!();
            reveal_strlit("cut");
            reveal_strlit("floor");
            reveal_strlit("round");
            reveal_strlit("missing");
            lemma_option(t0, "cast"@, json, "to"@, formal::Json::Str("int"@), t1);
            lemma_option(t1, "cast"@, json, "fraction"@, formal::Json::Str("cut"@), r.formal());
            let deep = lemma_called(r.formal(), "cast"@, json, x);
            reveal(form::function_form);
            reveal(form::cast_form);
            To::Int.lemma_reads();
            opentide_semantics::alike::lemma_word(said::Fraction::Cut, formal::Json::Str("cut"@));
            assert(opentide_semantics::canonical::get(r.formal(), "on_fail"@) is None);
            assert(opentide_semantics::canonical::get(r.formal(), "unit"@) is None);
        }
        lemma_gives_applied(r, f, given);
        assert(given =~= seq![first]);
    }
    r
}

/// `/`, which gives a float.
#[verus_spec(r =>
    ensures
        gives_applied(r, quotient(), seq![of, by]),
)]
fn divided(of: Term, by: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost (first, second_term) = (of, by); }
    let args = vec![of, by];
    proof_decl! { let ghost given = args@; }
    let called = call_of("divide", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let r = called.with("result", "real");
    proof! {
        let f = quotient();
        let json = each(given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs)) by {
            names!();
            reveal_strlit("divide");
            reveal_strlit("result");
            reveal_strlit("real");
            reveal_strlit("truncate");
            reveal_strlit("floor");
            lemma_option(t0, "divide"@, json, "result"@, formal::Json::Str("real"@), r.formal());
            let deep = lemma_called(r.formal(), "divide"@, json, x);
            reveal(form::function_form);
            reveal(form::divide_form);
            opentide_semantics::alike::lemma_word(said::Quotient::Real, formal::Json::Str("real"@));
        }
        lemma_gives_applied(r, f, given);
        assert(given =~= seq![first, second_term]);
    }
    r
}

verus! {

/// `/`.
pub open spec fn quotient() -> means::Function {
    means::Function::Divide { result: means::Choice::Set(said::Quotient::Real) }
}

/// How a half is rounded, as the environment takes it.
pub open spec fn half_taken(e: Env) -> said::Half {
    if second(e, "yaral:round_half"@) {
        said::Half::Even
    } else {
        said::Half::Away
    }
}

/// Rounding to some digits after the point.
pub open spec fn rounding(half: said::Half, digits: int) -> means::Function {
    means::Function::Round { half: means::Choice::Set(half), digits }
}

} // verus!
/// `round` to some digits, with the half open.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(
            w,
            r,
            at,
            meaning::applied(w.env, rounding(half_taken(w.env), match digits { Some(d) => d as int, None => 0 }), seq![v]),
        ),
)]
fn round_open(of: Term, digits: Option<u32>, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("round", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let why = unknown("round_half");
    let half = Choice::open(&why, Half::Away, Half::Even);
    proof_decl! { let ghost written = half.formal(); }
    let called = called.with("half", half);
    proof_decl! { let ghost t1 = called.formal(); }
    let r = match digits {
        Some(digits) => called.with("digits", digits),
        None => called,
    };
    proof! {
        let json = each(given);
        let places: int = match digits { Some(d) => d as int, None => 0 };
        let chosen = form::option::<said::Half>(written)->Some_0;
        let f = means::Function::Round { half: chosen, digits: places };
        names!();
        reveal_strlit("round");
        reveal_strlit("half");
        reveal_strlit("digits");
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs) && form::option::<said::Half>(written) == Some(chosen)) by {
            lemma_option(t0, "round"@, json, "half"@, written, t1);
            if digits is Some {
                lemma_option(t1, "round"@, json, "digits"@, digits->Some_0.formal(), r.formal());
            }
            let deep = lemma_called(r.formal(), "round"@, json, x);
            reveal(form::function_form);
            reveal(form::round_form);
        }
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, first, at, v) implies worth(
            w,
            r,
            at,
            meaning::applied(w.env, rounding(half_taken(w.env), places), seq![v]),
        ) by {
            let value = meaning::applied(w.env, rounding(half_taken(w.env), places), seq![v]);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(w, x, at, value) by {
                assert(given =~= seq![first]);
                lemma_open_option(why, Half::Away, Half::Even, chosen);
                assert(taken(w.env, chosen) == half_taken(w.env)) by {
                    reveal_strlit("yaral:");
                    reveal_strlit("yaral:round_half");
                    reveal_strlit("round_half");
                    assert(why.name() =~= "yaral:round_half"@);
                }
                assert(made_call(r, f, given));
                lemma_made(w, r, f, rounding(half_taken(w.env), places), given, at, seq![v]);
            }
        }
    }
    r
}

verus! {

/// Whether a call of `math.round` writes these digits, and ten to their power
/// is `tens` as a float.
pub open spec fn writes_digits(c: Call, digits: Option<u32>, tens: f64) -> bool {
    match digits {
        None => c.args@.len() == 1,
        Some(d) => {
            &&& c.args@.len() == 2 && d <= 15 && c.args@[1].value is Some
            &&& c.args@[1].value->Some_0.is matches Kind::Int(written) && written as int == d as int
            &&& forall|e: Env| #[trigger]
                meaning::applied(
                    e,
                    meaning::converted(said::Kind::Real, None),
                    seq![Value::Int(meaning::pow10(d as int))],
                ) == Value::Real(tens.to_bits_spec())
        },
    }
}

} // verus!
/// `math.round(x, places)`. Where a half goes is open, and so is what the digits
/// cut: the page gives 1.25 for two places of 1.2567.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "math.round"@ && writes_digits(c, digits, tens) && given.len() == c.args@.len()
                && worth(q.world, of, here, given[0])
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn rounded(of: Term, digits: Option<u32>, tens: f64, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let same = of.again();
    proof_decl! { let ghost same_term = same; }
    let made = round_open(same, digits, place);
    proof_decl! { let ghost made_term = made; }
    let made = if digits.is_some() {
        let multiplier = real_at(tens, place);
        proof_decl! { let ghost multiplier_term = multiplier; }
        let args = vec![of, multiplier];
        proof_decl! { let ghost multiplied = args@; }
        let whole = plain_of("multiply", args, place);
        proof_decl! { let ghost whole_term = whole; }
        let cut = cut_to_int(whole, place);
        proof_decl! { let ghost cut_term = cut; }
        let divisor = real_at(tens, place);
        proof_decl! { let ghost divisor_term = divisor; }
        let cut = divided(cut, divisor, place);
        proof_decl! { let ghost second_way = cut; }
        let why = unknown("round_digits");
        let either = Term::open(&why, made, cut);
        proof_decl! { let ghost either_term = either; }
        let either = put_at(either, place);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, first, at, v) && digits is Some implies worth(
                w,
                either,
                at,
                if second(w.env, "yaral:round_digits"@) {
                    cut_of(w.env, v, tens)
                } else {
                    meaning::applied(w.env, rounding(half_taken(w.env), digits->Some_0 as int), seq![v])
                },
            ) by {
                reveal_strlit("multiply");
                reveal_strlit("yaral:");
                reveal_strlit("yaral:round_digits");
                reveal_strlit("round_digits");
                assert(why.name() =~= "yaral:round_digits"@);
                let times = Value::Real(tens.to_bits_spec());
                let shifted = meaning::applied(w.env, means::Function::Multiply, seq![v, times]);
                assert(worth(w, multiplier_term, at, times));
                assert(multiplied =~= seq![first, multiplier_term]);
                assert(all_worth(w, multiplied, at, seq![v, times]));
                assert(plain_call("multiply"@, means::Function::Multiply));
                assert(worth(w, whole_term, at, shifted));
                assert(all_worth(w, seq![whole_term], at, seq![shifted]));
                let whole = meaning::applied(w.env, meaning::converted(said::Kind::Int, None), seq![shifted]);
                assert(worth(w, cut_term, at, whole));
                assert(worth(w, divisor_term, at, times));
                assert(all_worth(w, seq![cut_term, divisor_term], at, seq![whole, times]));
                let value = cut_of(w.env, v, tens);
                assert(worth(w, second_way, at, value));
                assert(worth(w, same_term, at, v));
                let rounded = meaning::applied(w.env, rounding(half_taken(w.env), digits->Some_0 as int), seq![v]);
                assert(worth(w, made_term, at, rounded));
                lemma_either(w, either_term, why, made_term, second_way, at, if second(w.env, why.name()) { value } else { rounded });
            }
        }
        either
    } else {
        made
    };
    proof_decl! { let ghost rounded_term = made; }
    let zero = int_at(0, place);
    proof_decl! { let ghost zero_term = zero; }
    let args = vec![made, zero];
    proof_decl! { let ghost last = args@; }
    let r = plain_of("coalesce", args, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "math.round"@ && writes_digits(c, digits, tens) && given.len() == c.args@.len()
                && worth(q.world, first, here, given[0])
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("coalesce");
            reveal_strlit("yaral:round_half");
            reveal_strlit("yaral:round_digits");
            let e = q.world.env;
            let v = given[0];
            let inner = if digits is Some && second(e, "yaral:round_digits"@) {
                cut_of(e, v, tens)
            } else {
                meaning::applied(e, rounding(half_taken(e), match digits { Some(d) => d as int, None => 0 }), seq![v])
            };
            assert(worth(q.world, same_term, here, v));
            assert(worth(q.world, rounded_term, here, inner));
            assert(worth(q.world, zero_term, here, Value::Int(0)));
            assert(last =~= seq![rounded_term, zero_term]);
            assert(all_worth(q.world, last, here, seq![inner, Value::Int(0)]));
            let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
            assert(plain_call("coalesce"@, coalesce));
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(e, coalesce, seq![inner, Value::Int(0)]));
        }
    }
    r
}

verus! {

/// What the digits past those asked for, cut off, leave.
pub open spec fn cut_of(e: Env, v: Value, tens: f64) -> Value {
    let times = Value::Real(tens.to_bits_spec());
    let shifted = meaning::applied(e, means::Function::Multiply, seq![v, times]);
    let whole = meaning::applied(e, meaning::converted(said::Kind::Int, None), seq![shifted]);
    meaning::applied(e, quotient(), seq![whole, times])
}

} // verus!

// ---- `arrays.min` -------------------------------------------------------------
/// The elements of a list that are not zero.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, at: Scope, items: Seq<Value>|
            #![trigger worth(q.world, of, at, Value::List(items)), nonzero(q, items)]
            worth(q.world, of, at, Value::List(items)) && plain_values(items) ==> worth(
                q.world,
                r,
                at,
                Value::List(nonzero(q, items)),
            ),
)]
fn without_zeros(of: Term, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let bare = Term::element("$x");
    proof_decl! { let ghost bare_term = bare; }
    let element = put_at(bare, place);
    proof_decl! { let ghost element_term = element; }
    let zero = int_at(0, place);
    proof_decl! { let ghost zero_term = zero; }
    let keep = unequal(element, zero, place);
    proof_decl! { let ghost holds = keep; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let called = call_of("list_filter", args, place);
    proof_decl! { let ghost t0 = called; }
    let named = called.with("as", "$x");
    proof_decl! { let ghost t1 = named; }
    let r = named.with("where", keep);
    proof! {
        assert(given =~= seq![first]);
        assert(is_filtered(r, first, "$x"@, holds)) by {
            names!();
            reveal_strlit("list_filter");
            reveal_strlit("as");
            reveal_strlit("where");
            reveal_strlit("$x");
            let json = each(given);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(
                means::Function::ListFilter { name: n, condition: p },
                xs,
                false,
            ) && n == "$x"@ && says(holds.formal(), *p) && opentide_lower_terms(each(seq![first]), xs)) by {
                lemma_option(t0.formal(), "list_filter"@, json, "as"@, formal::Json::Str("$x"@), t1.formal());
                lemma_option(t1.formal(), "list_filter"@, json, "where"@, holds.formal(), r.formal());
                let deep = lemma_called(r.formal(), "list_filter"@, json, x);
                reveal(form::function_form);
                reveal(form::list_filter_form);
                reveal(says);
                assert(given =~= seq![first]);
            }
        }
        assert forall|q: meaning::Asked, at: Scope, items: Seq<Value>|
            #![trigger worth(q.world, first, at, Value::List(items)), nonzero(q, items)]
            worth(q.world, first, at, Value::List(items)) && plain_values(items) implies worth(
                q.world,
                r,
                at,
                Value::List(nonzero(q, items)),
            ) by {
            let hold = |v: Value| differs(q, v, Value::Int(0));
            assert forall|i: int| 0 <= i < items.len() implies true_when(
                q.world,
                holds,
                at.element(0, "$x"@, #[trigger] items[i]),
                hold(items[i]),
            ) by {
                let there = at.element(0, "$x"@, items[i]);
                lemma_element_worth(q.world, bare_term, "$x"@, at, items[i]);
                assert(worth(q.world, element_term, there, items[i]));
                assert(worth(q.world, zero_term, there, Value::Int(0)));
                assert(!(items[i] is List) && !(items[i] is Missing));
            }
            lemma_filtered_list(q.world, r, first, "$x"@, holds, at, items, hold);
            let zeros = |x: Value| !meaning::equals(q, said::Case::Exact, x, Value::Int(0));
            lemma_filter_same(items, hold, zeros);
            assert(nonzero(q, items) == items.filter(zeros)) by {
                lemma_filter_same(items, zeros, |x: Value| !meaning::equals(q, said::Case::Exact, x, Value::Int(0)));
            }
        }
    }
    r
}

verus! {

/// Whether none of some values is absent, or a list.
pub open spec fn plain_values(items: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> !((#[trigger] items[i]) is Missing) && !(items[i] is List)
}

/// The values that are not zero.
pub open spec fn nonzero(q: meaning::Asked, items: Seq<Value>) -> Seq<Value> {
    items.filter(|x: Value| !meaning::equals(q, said::Case::Exact, x, Value::Int(0)))
}

/// Two predicates that agree on the values keep the same ones.
proof fn lemma_filter_same(
    items: Seq<Value>,
    one: spec_fn(Value) -> bool,
    other: spec_fn(Value) -> bool,
)
    requires
        forall|i: int| 0 <= i < items.len() ==> one(#[trigger] items[i]) == other(items[i]),
    ensures
        items.filter(one) == items.filter(other),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let before = items.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies one(#[trigger] before[i]) == other(
            before[i],
        ) by {
            assert(before[i] == items[i]);
        }
        lemma_filter_same(before, one, other);
        assert(one(items.last()) == other(items.last())) by {
            assert(items.last() == items[items.len() - 1]);
        }
    }
}

/// The element a list function looks at is worth the element it stands for.
proof fn lemma_element_worth(w: World, element: Term, name: Text, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(element.formal(), x) ==> x == means::Term::Element(name),
    ensures
        worth(w, element, at.element(0, name, v), v),
{
    reveal(gives);
    let there = at.element(0, name, v);
    assert forall|x: means::Term| #[trigger]
        says_term(element.formal(), x) implies opentide_lower_gives(w, x, there, v) by {
        assert forall|here: Scope| #[trigger] alike(here, there) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == v) by {
            lemma_element(w, name, here);
            assert(here.elements == there.elements);
        }
    }
}

} // verus!
/// `arrays.min`: "Returns the smallest element in an array or zero if the array
/// is empty. If the second, optional argument is set to true, elements equal to
/// zero are ignored."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.min"@ && asks_zeros(c, ignore) && given.len() == c.args@.len()
                && worth(q.world, of, here, given[0])
                && (ignore ==> (given[0] matches Value::List(items) && plain_values(items)))
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn minimum(of: Term, ignore: bool, place: ByteSpan) -> Term {
    proof_decl! { let ghost first = of; }
    let of = if ignore { without_zeros(of, place) } else { of };
    proof_decl! { let ghost kept = of; }
    let args = vec![of];
    proof_decl! { let ghost listed_terms = args@; }
    let sorted = plain_of("list_sort", args, place);
    proof_decl! { let ghost sorted_term = sorted; }
    let zero = int_at(0, place);
    proof_decl! { let ghost zero_term = zero; }
    let args = vec![sorted, zero];
    proof_decl! { let ghost got = args@; }
    let least = plain_of("get", args, place);
    proof_decl! { let ghost least_term = least; }
    let other = int_at(0, place);
    proof_decl! { let ghost other_term = other; }
    let args = vec![least, other];
    proof_decl! { let ghost last = args@; }
    let r = plain_of("coalesce", args, place);
    proof! {
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "arrays.min"@ && asks_zeros(c, ignore) && given.len() == c.args@.len()
                && worth(q.world, first, here, given[0])
                && (ignore ==> (given[0] matches Value::List(items) && plain_values(items)))
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            names!();
            reveal_strlit("list_sort");
            reveal_strlit("get");
            reveal_strlit("coalesce");
            let e = q.world.env;
            let of_value = if ignore {
                Value::List(nonzero(q, given[0]->List_0))
            } else {
                given[0]
            };
            if ignore {
                assert(given[0] == Value::List(given[0]->List_0));
                assert(listed(given[0]) == given[0]->List_0);
            }
            assert(worth(q.world, kept, here, of_value));
            assert(listed_terms =~= seq![kept]);
            assert(all_worth(q.world, listed_terms, here, seq![of_value]));
            assert(plain_call("list_sort"@, means::Function::ListSort));
            let sorted_value = meaning::applied(e, means::Function::ListSort, seq![of_value]);
            assert(worth(q.world, sorted_term, here, sorted_value));
            assert(worth(q.world, zero_term, here, Value::Int(0)));
            assert(got =~= seq![sorted_term, zero_term]);
            assert(all_worth(q.world, got, here, seq![sorted_value, Value::Int(0)]));
            assert(plain_call("get"@, means::Function::Get));
            let found = meaning::applied(e, means::Function::Get, seq![sorted_value, Value::Int(0)]);
            assert(worth(q.world, least_term, here, found));
            assert(worth(q.world, other_term, here, Value::Int(0)));
            assert(last =~= seq![least_term, other_term]);
            assert(all_worth(q.world, last, here, seq![found, Value::Int(0)]));
            let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
            assert(plain_call("coalesce"@, coalesce));
            assert(meaning::coded(q, c, span, given, otherwise) == meaning::applied(e, coalesce, seq![found, Value::Int(0)]));
        }
    }
    r
}

verus! {

/// Whether a call of `arrays.min` has a second argument that is written, and
/// `ignore` says whether it is `true`.
pub open spec fn asks_zeros(c: Call, ignore: bool) -> bool {
    ||| c.args@.len() == 1 && !ignore
    ||| c.args@.len() == 2 && c.args@[1].value is Some && ignore == (c.args@[1].value->Some_0.is
        == Kind::Bool(true)) && (match c.args@[1].value->Some_0.is {
        Kind::Text(_) | Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) => true,
        Kind::Duration(_) | Kind::Bool(_) => true,
        Kind::Broken(parts) => parts@.len() == 0,
        _ => false,
    })
}

} // verus!

// ---- `re.capture`, `re.capture_all`, `re.replace` -----------------------------
verus! {

/// The texts that a pattern argument may be: what stands between the slashes, or
/// each reading of a string.
pub open spec fn texts_in(is: Kind) -> Seq<Text> {
    match is {
        Kind::Regex(p) => seq![p@],
        Kind::Text(of) => of@.map_values(|t: String| t@),
        _ => Seq::empty(),
    }
}

/// `re.capture` of one pattern: its group where it has one, else the match.
pub open spec fn capture_of(
    pattern: Text,
    case: said::Case,
    group: nat,
    all: bool,
) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(said::Dialect::Re2),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(means::CaptureGroup::Number(group)),
        no_match: means::Choice::Set(said::NoMatch::Empty),
        all: means::Choice::Set(all),
        max: None,
    }
}

/// Whether these are the patterns of a call, each with the case it is asked in
/// and the number of its groups.
pub open spec fn asked_patterns(
    q: meaning::Asked,
    c: Call,
    of: Seq<(&str, Choice<Case>, u32)>,
) -> bool {
    let texts = texts_in(c.args@[1].value->Some_0.is);
    &&& of.len() == texts.len()
    &&& 1 <= of.len() <= 2
    &&& forall|k: int|
        0 <= k < of.len() ==> {
            let said = meaning::cased_pattern(q, #[trigger] texts[k], c.nocase);
            &&& of[k].0@ == said.0 && of[k].0@.len() > 0
            &&& reads_case(Some(of[k].1.formal()), q.world.env, said.1)
            &&& of[k].2 as nat == meaning::groups(said.0) && of[k].2 <= 1
        }
}

} // verus!
/// The texts a pattern may be, written as a string or between slashes.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => of@.map_values(|t: String| t@) == texts_in(part.is) && of@.len() > 0,
            None => forall|env: Env| #[trigger] meaning::pattern_text(env, *part) is None,
        },
)]
pub(super) fn patterns_of(part: &Part) -> Option<Vec<String>> {
    let mut of: Vec<String> = Vec::new();
    match &part.is {
        Kind::Regex(pattern) => {
            of.push(pattern.clone());
            proof! { assert(of@.map_values(|t: String| t@) =~= seq![pattern@]); }
            Some(of)
        }
        Kind::Text(readings) => {
            if readings.is_empty() {
                return None;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= readings@.len(),
                    of@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] of@[k])@ == readings@[k]@,
                decreases readings@.len() - i,
            ))]
            while i < readings.len() {
                of.push(readings[i].clone());
                i += 1;
            }
            proof! { assert(of@.map_values(|t: String| t@) =~= readings@.map_values(|t: String| t@)); }
            Some(of)
        }
        _ => None,
    }
}

/// A YARA-L replacement as the core's: `\1` is `${1}`, and `$` is itself.
#[verus_spec(r =>
    ensures
        r@ == meaning::replacement(text@),
)]
#[expect(clippy::manual_range_contains, reason = "a range has no contract for a character")]
pub(super) fn replacement(text: &str) -> String {
    let of = characters(text);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == text@,
            out@ + meaning::replacement(of@.skip(i as int)) == meaning::replacement(text@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost rest = of@.skip(i as int);
            let ghost before = out@;
        }
        proof! {
            assert(rest[0] == of@[i as int]);
            assert(rest.drop_first() =~= of@.skip(i + 1));
            if i + 1 < of@.len() {
                assert(rest[1] == of@[i + 1]);
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
        }
        let c = of[i];
        if c == '$' {
            out.push('$');
            out.push('$');
            i += 1;
            proof! { assert(out@ + meaning::replacement(of@.skip(i as int)) =~= before + meaning::replacement(rest)); }
        } else if c == '\\' && i + 1 < of.len() {
            let d = of[i + 1];
            if '0' <= d && d <= '9' {
                out.push('$');
                out.push('{');
                out.push(d);
                out.push('}');
            } else {
                out.push(d);
            }
            i += 2;
            proof! { assert(out@ + meaning::replacement(of@.skip(i as int)) =~= before + meaning::replacement(rest)); }
        } else {
            out.push(c);
            i += 1;
            proof! { assert(out@ + meaning::replacement(of@.skip(i as int)) =~= before + meaning::replacement(rest)); }
        }
    }
    proof! {
        assert(of@.skip(i as int) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    out
}

/// The arguments of `re.capture`, where its pattern is written.
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] stand(c, args@) ==> match r {
            Some((of, patterns)) => c.args@.len() == 2 && c.args@[0].value == Some(*of)
                && c.args@[1].value is Some && patterns@.map_values(|t: String| t@) == texts_in(
                c.args@[1].value->Some_0.is,
            ) && patterns@.len() > 0,
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                (c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@)
                    ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        },
)]
#[expect(clippy::manual_map, reason = "the proof reads both arms; a closure carries no contract")]
pub(super) fn capture_form<'a>(args: &Arguments<'a>) -> Option<(&'a Part, Vec<String>)> {
    let r = if args.len() == 2 {
        match patterns_of(args[1].1) {
            Some(patterns) => Some((args[0].1, patterns)),
            None => None,
        }
    } else {
        None
    };
    proof! {
        assert forall|c: Call| #[trigger] stand(c, args@) implies match r {
            Some((of, patterns)) => c.args@.len() == 2 && c.args@[0].value == Some(*of)
                && c.args@[1].value is Some && patterns@.map_values(|t: String| t@) == texts_in(
                c.args@[1].value->Some_0.is,
            ) && patterns@.len() > 0,
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                (c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@)
                    ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        } by {
            names!();
            if args@.len() == 2 {
                assert(c.args@[0].value == Some(*args@[0].1));
                assert(c.args@[1].value == Some(*args@[1].1));
            }
        }
    }
    r
}

/// One pattern's capture.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, c: said::Case|
            #![trigger worth(w, *of, at, v), reads_case(Some(case.formal()), w.env, c)]
            pattern@.len() > 0 && reads_case(Some(case.formal()), w.env, c) && worth(w, *of, at, v)
                ==> worth(w, r, at, meaning::applied(w.env, capture_of(pattern@, c, group as nat, all), seq![v])),
)]
fn capture_one(
    of: &Term,
    pattern: &str,
    case: Choice<Case>,
    group: u32,
    all: bool,
    place: ByteSpan,
) -> Term {
    let same = of.again();
    proof_decl! { let ghost first = same; }
    let args = vec![same];
    proof_decl! { let ghost given = args@; }
    let called = call_of("capture", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("pattern", pattern);
    proof_decl! { let ghost t1 = called.formal(); }
    let called = called.with("dialect", "re2");
    proof_decl! { let ghost t2 = called.formal(); }
    proof_decl! { let ghost written = case.formal(); }
    let called = called.with("case", case);
    proof_decl! { let ghost t3 = called.formal(); }
    let called = called.with("group", group);
    proof_decl! { let ghost t4 = called.formal(); }
    let called = called.with("no_match", "empty");
    proof_decl! { let ghost t5 = called.formal(); }
    let r = if all {
        called.with("all", true)
    } else {
        called
    };
    proof! {
        let json = each(given);
        let chosen = form::option::<said::Case>(written)->Some_0;
        let f = means::Function::Capture {
            pattern: pattern@,
            dialect: means::Choice::Set(said::Dialect::Re2),
            case: chosen,
            flags: Seq::empty(),
            group: Some(means::CaptureGroup::Number(group as nat)),
            no_match: means::Choice::Set(said::NoMatch::Empty),
            all: means::Choice::Set(all),
            max: None,
        };
        names!();
        reveal_strlit("capture");
        reveal_strlit("pattern");
        reveal_strlit("dialect");
        reveal_strlit("case");
        reveal_strlit("group");
        reveal_strlit("no_match");
        reveal_strlit("all");
        reveal_strlit("re2");
        if pattern@.len() > 0 {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs) && form::option::<said::Case>(written) == Some(chosen)) by {
                lemma_option(t0, "capture"@, json, "pattern"@, formal::Json::Str(pattern@), t1);
                lemma_option(t1, "capture"@, json, "dialect"@, formal::Json::Str("re2"@), t2);
                lemma_option(t2, "capture"@, json, "case"@, written, t3);
                lemma_option(t3, "capture"@, json, "group"@, formal::Json::Int(group as int), t4);
                lemma_option(t4, "capture"@, json, "no_match"@, formal::Json::Str("empty"@), t5);
                if all {
                    lemma_option(t5, "capture"@, json, "all"@, formal::Json::Bool(true), r.formal());
                    lemma_true();
                }
                let deep = lemma_called(r.formal(), "capture"@, json, x);
                reveal(form::function_form);
                reveal(form::capture_form);
                Dialect::Re2.lemma_reads();
                lemma_no_match_empty();
                assert(opentide_semantics::canonical::get(r.formal(), "flags"@) is None);
                assert(opentide_semantics::canonical::get(r.formal(), "max"@) is None);
                assert(!all ==> opentide_semantics::canonical::get(r.formal(), "all"@) is None);
            }
            assert forall|w: World, at: Scope, v: Value, c: said::Case|
                #![trigger worth(w, *of, at, v), reads_case(Some(written), w.env, c)]
                reads_case(Some(written), w.env, c) && worth(w, *of, at, v)
                    implies worth(w, r, at, meaning::applied(w.env, capture_of(pattern@, c, group as nat, all), seq![v])) by {
                let value = meaning::applied(w.env, capture_of(pattern@, c, group as nat, all), seq![v]);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(w, x, at, value) by {
                    assert(given =~= seq![first]);
                    assert(worth(w, first, at, v));
                    assert(taken(w.env, chosen) == c);
                    assert(made_call(r, f, given));
                    lemma_made(w, r, f, capture_of(pattern@, c, group as nat, all), given, at, seq![v]);
                }
            }
        }
    }
    r
}

/// `re.capture` and `re.capture_all` of the patterns the query may mean: "If the
/// regular expression contains 0 capture groups, the function returns the first
/// entire matching substring. If … 1 capture group, it returns the first
/// matching substring for the capture group."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            (c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@)
                && all == (c.name@ == "re.capture_all"@) && c.args@.len() == 2 && given.len() == 2
                && c.args@[1].value is Some && asked_patterns(q, c, patterns@)
                && worth(q.world, *of, here, given[0])
                ==> (r matches Some(made) && worth(q.world, made, here, meaning::coded(q, c, span, given, otherwise))),
)]
pub(super) fn captured(
    of: &Term,
    patterns: Vec<(&str, Choice<Case>, u32)>,
    all: bool,
    place: ByteSpan,
) -> Option<Term> {
    proof_decl! { let ghost every = patterns@; }
    let mut patterns = patterns;
    let last = patterns.pop()?;
    let before = patterns.pop();
    let last = capture_one(of, last.0, last.1, last.2, all, place);
    proof_decl! { let ghost last_term = last; }
    match before {
        None => {
            proof! {
                assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                    #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                    (c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@)
                        && all == (c.name@ == "re.capture_all"@) && c.args@.len() == 2 && given.len() == 2
                        && c.args@[1].value is Some && asked_patterns(q, c, every) && every.len() == 1
                        && worth(q.world, *of, here, given[0])
                        implies worth(q.world, last, here, meaning::coded(q, c, span, given, otherwise)) by {
                    lemma_capture_coded(q, c, span, given, otherwise, every, 0);
                }
            }
            Some(last)
        }
        Some(first) => {
            let first = capture_one(of, first.0, first.1, first.2, all, place);
            proof_decl! { let ghost first_term = first; }
            let why = unknown("string_escape");
            let r = Term::open(&why, first, last);
            proof! {
                assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                    #![trigger worth(q.world, *of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
                    (c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@)
                        && all == (c.name@ == "re.capture_all"@) && c.args@.len() == 2 && given.len() == 2
                        && c.args@[1].value is Some && asked_patterns(q, c, every) && every.len() == 2
                        && worth(q.world, *of, here, given[0])
                        implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
                    reveal_strlit("yaral:");
                    reveal_strlit("yaral:string_escape");
                    reveal_strlit("string_escape");
                    assert(why.name() =~= "yaral:string_escape"@);
                    let value = meaning::coded(q, c, span, given, otherwise);
                    if second(q.world.env, why.name()) {
                        lemma_capture_coded(q, c, span, given, otherwise, every, 1);
                    } else {
                        lemma_capture_coded(q, c, span, given, otherwise, every, 0);
                    }
                    lemma_either(q.world, r, why, first_term, last_term, here, value);
                }
            }
            Some(r)
        }
    }
}

verus! {

/// The call's value is that of the capture of the reading that is taken.
proof fn lemma_capture_coded(
    q: meaning::Asked,
    c: Call,
    span: ByteSpan,
    given: Seq<Value>,
    otherwise: Value,
    of: Seq<(&str, Choice<Case>, u32)>,
    taken_one: int,
)
    requires
        c.name@ == "re.capture"@ || c.name@ == "re.capture_all"@,
        c.args@.len() == 2,
        given.len() == 2,
        c.args@[1].value is Some,
        asked_patterns(q, c, of),
        0 <= taken_one < of.len(),
        taken_one == if of.len() == 2 && second(q.world.env, "yaral:string_escape"@) {
            1int
        } else {
            0int
        },
    ensures
        ({
            let said = meaning::cased_pattern(
                q,
                texts_in(c.args@[1].value->Some_0.is)[taken_one],
                c.nocase,
            );
            meaning::coded(q, c, span, given, otherwise) == meaning::applied(
                q.world.env,
                capture_of(
                    of[taken_one].0@,
                    said.1,
                    of[taken_one].2 as nat,
                    c.name@ == "re.capture_all"@,
                ),
                seq![given[0]],
            )
        }),
{
    names!();
    let part = c.args@[1].value->Some_0;
    let texts = texts_in(part.is);
    assert(meaning::pattern_text(q.world.env, part) == Some(texts[taken_one])) by {
        match part.is {
            Kind::Regex(p) => {},
            Kind::Text(readings) => {
                assert(texts.len() == readings@.len());
                assert(texts[taken_one] == readings@[taken_one]@);
            },
            _ => {},
        }
    }
    assert(meaning::one_group_at_most(q, part, c.nocase)) by {
        match part.is {
            Kind::Text(readings) => {
                assert forall|k: int| 0 <= k < readings@.len() implies meaning::groups(
                    meaning::cased_pattern(q, (#[trigger] readings@[k])@, c.nocase).0,
                ) <= 1 by {
                    assert(texts[k] == readings@[k]@);
                }
            },
            Kind::Regex(p) => {
                assert(texts[0] == p@);
            },
            _ => {},
        }
    }
}

} // verus!
/// The arguments of `re.replace`, where its pattern and its replacement are
/// written.
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] stand(c, args@) ==> match r {
            Some((of, patterns, with)) => c.args@.len() == 3 && c.args@[0].value == Some(*of)
                && c.args@[1].value is Some && patterns@.map_values(|t: String| t@) == texts_in(
                c.args@[1].value->Some_0.is,
            ) && patterns@.len() > 0 && c.args@[2].value is Some
                && (meaning::literal_text(c.args@[2].value->Some_0) matches Some(written)
                && with@ == meaning::replacement(written)),
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "re.replace"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        },
)]
pub(super) fn replace_form<'a>(args: &Arguments<'a>) -> Option<(&'a Part, Vec<String>, String)> {
    let r = if args.len() == 3 {
        match (patterns_of(args[1].1), string_of(args[2].1)) {
            (Some(patterns), Some(with)) => Some((args[0].1, patterns, replacement(&with))),
            _ => None,
        }
    } else {
        None
    };
    proof! {
        assert forall|c: Call| #[trigger] stand(c, args@) implies match r {
            Some((of, patterns, with)) => c.args@.len() == 3 && c.args@[0].value == Some(*of)
                && c.args@[1].value is Some && patterns@.map_values(|t: String| t@) == texts_in(
                c.args@[1].value->Some_0.is,
            ) && patterns@.len() > 0 && c.args@[2].value is Some
                && (meaning::literal_text(c.args@[2].value->Some_0) matches Some(written)
                && with@ == meaning::replacement(written)),
            None => forall|q: meaning::Asked, span: ByteSpan, given: Seq<Value>, otherwise: Value|
                c.name@ == "re.replace"@ ==> #[trigger] meaning::coded(q, c, span, given, otherwise) == otherwise,
        } by {
            names!();
            if args@.len() == 3 {
                assert(c.args@[0].value == Some(*args@[0].1));
                assert(c.args@[1].value == Some(*args@[1].1));
                assert(c.args@[2].value == Some(*args@[2].1));
            }
        }
    }
    r
}

/// `re.replace`: "Performs a regular expression replacement."
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, of, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "re.replace"@ && c.args@.len() == 3 && given.len() == 3 && c.args@[1].value is Some
                && c.args@[2].value is Some && replaces(q, c, pattern, case, with@)
                && worth(q.world, of, here, given[0])
                && worth(q.world, pattern, here, Value::Str(read_by(q, c).0))
                ==> worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)),
)]
pub(super) fn replaced(
    of: Term,
    pattern: Term,
    case: Choice<Case>,
    with: &str,
    place: ByteSpan,
) -> Term {
    proof_decl! { let ghost (first, second_term, written) = (of, pattern, case.formal()); }
    proof_decl! { let ghost mode = case; }
    let by = text_at(with, place);
    proof_decl! { let ghost third = by; }
    let args = vec![of, pattern, by];
    proof_decl! { let ghost given_terms = args@; }
    let called = call_of("replace", args, place);
    proof_decl! { let ghost t0 = called.formal(); }
    let called = called.with("dialect", "re2");
    proof_decl! { let ghost t1 = called.formal(); }
    let r = called.with("case", case);
    proof! {
        names!();
        reveal_strlit("replace");
        reveal_strlit("dialect");
        reveal_strlit("case");
        reveal_strlit("re2");
        let json = each(given_terms);
        let chosen = form::option::<said::Case>(written)->Some_0;
        let f = means::Function::Replace {
            dialect: Some((means::Choice::Set(said::Dialect::Re2), Seq::empty())),
            case: chosen,
            first: means::Choice::Set(false),
        };
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && opentide_lower_terms(json, xs) && form::option::<said::Case>(written) == Some(chosen)) by {
            lemma_option(t0, "replace"@, json, "dialect"@, formal::Json::Str("re2"@), t1);
            lemma_option(t1, "replace"@, json, "case"@, written, r.formal());
            let deep = lemma_called(r.formal(), "replace"@, json, x);
            reveal(form::function_form);
            reveal(form::replace_form);
            Dialect::Re2.lemma_reads();
            assert(opentide_semantics::canonical::get(r.formal(), "flags"@) is None);
            assert(opentide_semantics::canonical::get(r.formal(), "first"@) is None);
        }
        assert forall|q: meaning::Asked, here: Scope, c: Call, span: ByteSpan, given: Seq<Value>, otherwise: Value|
            #![trigger worth(q.world, first, here, given[0]), meaning::coded(q, c, span, given, otherwise)]
            c.name@ == "re.replace"@ && c.args@.len() == 3 && given.len() == 3 && c.args@[1].value is Some
                && c.args@[2].value is Some && replaces(q, c, second_term, mode, with@)
                && worth(q.world, first, here, given[0])
                && worth(q.world, second_term, here, Value::Str(read_by(q, c).0))
                implies worth(q.world, r, here, meaning::coded(q, c, span, given, otherwise)) by {
            let said = read_by(q, c);
            let g = means::Function::Replace {
                dialect: Some((means::Choice::Set(said::Dialect::Re2), Seq::empty())),
                case: means::Choice::Set(said.1),
                first: means::Choice::Set(false),
            };
            let values = seq![given[0], Value::Str(said.0), Value::Str(with@)];
            let value = meaning::coded(q, c, span, given, otherwise);
            assert(value == meaning::applied(q.world.env, g, values));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies opentide_lower_gives(q.world, x, here, value) by {
                assert(given_terms =~= seq![first, second_term, third]);
                assert(worth(q.world, third, here, Value::Str(with@)));
                assert(worth(q.world, given_terms[0], here, values[0]));
                assert(worth(q.world, given_terms[1], here, values[1]));
                assert(worth(q.world, given_terms[2], here, values[2]));
                assert(taken(q.world.env, chosen) == said.1);
                assert(made_call(r, f, given_terms));
                lemma_made(q.world, r, f, g, given_terms, here, values);
            }
        }
    }
    r
}

verus! {

/// The pattern of a `re.replace` that is taken, without its `(?i)`, and the
/// case it is asked in.
pub open spec fn read_by(q: meaning::Asked, c: Call) -> (Text, said::Case) {
    meaning::cased_pattern(
        q,
        meaning::pattern_text(q.world.env, c.args@[1].value->Some_0)->Some_0,
        c.nocase,
    )
}

/// Whether what a `re.replace` is written with is what the call means: the case
/// is that of the pattern taken, and the replacement the call's.
pub open spec fn replaces(
    q: meaning::Asked,
    c: Call,
    pattern: Term,
    case: Choice<Case>,
    with: Text,
) -> bool {
    &&& meaning::pattern_text(q.world.env, c.args@[1].value->Some_0) is Some
    &&& reads_case(Some(case.formal()), q.world.env, read_by(q, c).1)
    &&& meaning::literal_text(c.args@[2].value->Some_0) matches Some(written) && with
        == meaning::replacement(written)
}

} // verus!
