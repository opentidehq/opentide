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
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words as said;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Call;
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

use super::funcs::string_of;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
    made_call,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
use crate::words::{Case, Dialect};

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
