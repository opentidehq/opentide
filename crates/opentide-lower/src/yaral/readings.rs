//! `re.capture`, `re.capture_all` and `re.replace` with a regular expression whose string
//! has an escape that no page has: the pattern is one of two readings, and the environment
//! says which (profile, open `string_escape`).
//!
//! What is proved: the term of a reading is worth what `meaning::functions` says of a text
//! by that reading, and a choice of two terms is worth the one that the environment takes.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, captured, function, rewritten, some_list, some_missing};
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
use opentide_semantics::same_case::lemma_regex_flag;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use super::captures::replacement;
#[cfg(verus_keep_ghost)]
use super::captures::{asked_of, each_holds, lemma_captured, lemma_found};
#[cfg(verus_keep_ghost)]
use super::coded::lemma_same_worth;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{capture, replace, replaces, template};
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, dressed, each, plainly, put_in, says_term, term_opens};
use crate::texts::behind_flag;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_text_worth, second, worth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A reading as the module writes it: without the `(?i)` that it may start with, and the
/// letter case that it goes by.
pub(super) open spec fn unflagged(reading: Text) -> (Text, Case) {
    if "(?i)"@.is_prefix_of(reading) {
        (reading.skip(4), Case::Simple)
    } else {
        (reading, Case::Exact)
    }
}

/// Whether a pattern is read and has so many groups, one at most.
pub(super) open spec fn has_group(pattern: Text, group: nat, every: bool) -> bool {
    &&& group <= 1
    &&& read_pattern(
        Dialect::Re2,
        pattern,
        Seq::empty(),
        Case::Exact,
        asked_of(every),
    ) matches Some(of) && of.groups == group
}

/// What a reading finds is what its module's form finds.
proof fn lemma_unflagged(reading: Text, asks: Asks, s: Text)
    ensures
        regex_matches(
            Dialect::Re2,
            unflagged(reading).0,
            Seq::empty(),
            unflagged(reading).1,
            asks,
            s,
        ) == regex_matches(Dialect::Re2, reading, Seq::empty(), Case::Exact, asks, s),
{
    if "(?i)"@.is_prefix_of(reading) {
        reveal_strlit("(?i)");
        assert("(?i)"@ + reading.skip(4) =~= reading);
        lemma_regex_flag(reading.skip(4), Seq::empty(), asks, s);
    }
}

/// The function that `re.capture` is by one of two readings.
spec fn takes(pattern: Text, case: Case, group: nat, every: bool) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Re2),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Empty),
        all: means::Choice::Set(every),
        max: None,
    }
}

/// What the function gives of a text is what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_captures(
    e: Env,
    reading: Text,
    group: nat,
    every: bool,
    v: Value,
    unknown: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) is Str,
        has_group(reading, group, every),
        every ==> each_holds(reading, v),
    ensures
        call(
            e,
            takes(unflagged(reading).0, unflagged(reading).1, group, every),
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(capture(v, reading, every, unknown)),
{
    let s = one(v)->Str_0;
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    reveal(call);
    reveal(function);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    assert(as_text(own[0]) == Some(s));
    lemma_unflagged(reading, asked_of(every), s);
    lemma_found(reading, every, s);
    let found = regex_matches(
        Dialect::Re2,
        reading,
        Seq::empty(),
        Case::Exact,
        asked_of(every),
        s,
    )->0;
    if every {
        assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).groups.len()
            == group + 1 && found[i].groups[group as int] is Some by {}
        lemma_captured(found, group);
        assert(capture(v, reading, every, unknown)->List_0 =~= captured(
            found,
            CaptureGroup::Number(group),
        ));
    }
}

/// The call that is made is that function's.
#[verifier::spinoff_prover]
proof fn lemma_made_capture(
    first: Term,
    m: Seq<Term>,
    r: Term,
    args: Seq<Term>,
    pattern: Text,
    case: Case,
    group: nat,
    every: bool,
)
    requires
        dressed(first.formal(), call_json("capture"@, each(args))),
        m.len() == 5,
        put_in(first.formal(), "pattern"@, formal::Json::Str(pattern), m[0].formal()),
        put_in(m[0].formal(), "dialect"@, Dialect::Re2.formal(), m[1].formal()),
        put_in(m[1].formal(), "case"@, case.formal(), m[2].formal()),
        put_in(m[2].formal(), "group"@, formal::Json::Int(group as int), m[3].formal()),
        put_in(m[3].formal(), "no_match"@, formal::Json::Str("empty"@), m[4].formal()),
        if every {
            put_in(m[4].formal(), "all"@, formal::Json::Bool(true), r.formal())
        } else {
            r == m[4]
        },
    ensures
        made_call(r, takes(pattern, case, group, every), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "flags" "group" "no_match" "all" "max" "call" "args" "lists" "field" "const" "open" "missing" "empty"];
    Dialect::Re2.lemma_reads();
    case.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    assert("missing"@.len() != "empty"@.len());
    lemma_word(NoMatch::Empty, formal::Json::Str("empty"@));
    let of = each(args);
    let name = "capture"@;
    lemma_calls(name, of);
    letters!["at" "via" "written"];
    let whole = call_json(name, of);
    assert(crate::called::calls(first.formal(), name, of));
    assert(get(whole, "flags"@) is None && get(whole, "max"@) is None && get(
        whole,
        "all"@,
    ) is None);
    assert(get(first.formal(), "flags"@) is None && get(first.formal(), "max"@) is None && get(
        first.formal(),
        "all"@,
    ) is None);
    lemma_option(first.formal(), name, of, "pattern"@, formal::Json::Str(pattern), m[0].formal());
    lemma_option(m[0].formal(), name, of, "dialect"@, Dialect::Re2.formal(), m[1].formal());
    lemma_option(m[1].formal(), name, of, "case"@, case.formal(), m[2].formal());
    lemma_option(m[2].formal(), name, of, "group"@, formal::Json::Int(group as int), m[3].formal());
    lemma_option(m[3].formal(), name, of, "no_match"@, formal::Json::Str("empty"@), m[4].formal());
    if every {
        lemma_option(m[4].formal(), name, of, "all"@, formal::Json::Bool(true), r.formal());
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == takes(pattern, case, group, every)
        && crate::made::terms_say(of, xs)) by {
        let deep = lemma_called(r.formal(), name, of, x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

/// One of two terms is worth what the one that the environment takes is.
proof fn lemma_either(w: World, r: Term, why: Unknown, a: Term, b: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                a.formal(),
                b.formal(),
            )),
        worth(
            w,
            if second(w.env, why.name()) {
                b
            } else {
                a
            },
            at,
            v,
        ),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let open = x->Open_0;
        let of = open.candidates->0;
        assert(term_opens(open, why, a.formal(), b.formal()));
        assert(says_term(a.formal(), of[0]) && says_term(b.formal(), of[1]));
        lemma_open_term_taken(w, open, at, v);
    }
}

/// The one of two readings that an environment takes.
pub(super) open spec fn chosen(second: bool, short: Text, long: Text) -> Text {
    if second {
        long
    } else {
        short
    }
}

/// The function that `re.replace` is by one of two readings.
spec fn swaps(case: Case) -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
        case: means::Choice::Set(case),
        first: means::Choice::Set(false),
    }
}

/// The call that is made is that function's.
#[verifier::spinoff_prover]
proof fn lemma_made_swap(first: Term, m: Term, r: Term, args: Seq<Term>, case: Case)
    requires
        dressed(first.formal(), call_json("replace"@, each(args))),
        put_in(first.formal(), "dialect"@, Dialect::Re2.formal(), m.formal()),
        put_in(m.formal(), "case"@, case.formal(), r.formal()),
    ensures
        made_call(r, swaps(case), args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first" "call" "args" "lists" "field" "const" "open"];
    Dialect::Re2.lemma_reads();
    case.lemma_reads();
    let of = each(args);
    lemma_calls("replace"@, of);
    letters!["at" "via" "written"];
    let whole = call_json("replace"@, of);
    assert(crate::called::calls(first.formal(), "replace"@, of));
    assert(get(whole, "flags"@) is None && get(whole, "first"@) is None);
    assert(get(first.formal(), "flags"@) is None && get(first.formal(), "first"@) is None);
    lemma_option(first.formal(), "replace"@, of, "dialect"@, Dialect::Re2.formal(), m.formal());
    lemma_option(m.formal(), "replace"@, of, "case"@, case.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == swaps(case) && crate::made::terms_say(
        of,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "replace"@, of, x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// What the function gives of three texts.
#[verifier::spinoff_prover]
proof fn lemma_function_swaps(
    e: Env,
    case: Case,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 3,
        args[0] is Str,
        args[1] is Str,
        args[2] is Str,
    ensures
        function(e, swaps(case), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Re2,
                args[1]->Str_0,
                Seq::empty(),
                case,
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

/// What the function gives of texts is what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_swaps(
    e: Env,
    v: Value,
    reading: Text,
    new: Text,
    unknown: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) is Str,
        replaces(reading, new),
    ensures
        call(
            e,
            swaps(unflagged(reading).1),
            seq![v, Value::Str(unflagged(reading).0), Value::Str(template(new))],
            false,
            inner,
        ) == Ok::<Value, Stop>(replace(v, reading, new, unknown)),
{
    let args = seq![v, Value::Str(unflagged(reading).0), Value::Str(template(new))];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= seq![one(v), args[1], args[2]]);
    reveal(call);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    lemma_function_swaps(e, unflagged(reading).1, own, inner);
    lemma_unflagged(reading, Asks::Groups, one(v)->Str_0);
    lemma_found(reading, true, one(v)->Str_0);
}

} // verus!

/// What one reading of a pattern finds first in a text, or each time: its group where it
/// has one, else the whole match. `open` is the letter case that a search leaves open.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        open is None ==> forall|w: World, at: Scope, v: Value, unknown: Value|
            #![trigger worth(w, *of, at, v), capture(v, reading@, every, unknown)]
            worth(w, *of, at, v) && one(v) is Str && has_group(reading@, group as nat, every) && (every
                ==> each_holds(reading@, v)) ==> worth(w, r, at, capture(v, reading@, every, unknown)),
)]
fn found_by(
    of: &Term,
    reading: &str,
    group: u32,
    every: bool,
    open: Option<Choice<Case>>,
    place: ByteSpan,
) -> Term {
    let value = of.again();
    proof_decl! { let ghost (had, kept) = (value, open is None); }
    let (pattern, case) = match behind_flag(reading) {
        Some(rest) => (rest, Choice::of(Case::Simple)),
        None => (
            reading,
            match open {
                Some(case) => case,
                None => Choice::of(Case::Exact),
            },
        ),
    };
    let args = vec![value];
    proof! {
        assert(args@ =~= seq![had]);
        letters!["capture" "pattern" "dialect" "case" "group" "all" "no_match" "call" "args" "at" "via"];
    }
    let bare = Term::call("capture", args);
    let made = bare.at(place, &[]);
    proof_decl! { let ghost first = made; }
    let made = made.with("pattern", pattern);
    proof_decl! { let ghost m0 = made; }
    let made = made.with("dialect", Dialect::Re2);
    proof_decl! { let ghost m1 = made; }
    let made = made.with("case", case);
    proof_decl! { let ghost m2 = made; }
    let made = made.with("group", group);
    proof_decl! { let ghost m3 = made; }
    let made = made.with("no_match", "empty");
    proof_decl! { let ghost m4 = made; }
    let r = if every { made.with("all", true) } else { made };
    proof! {
        if kept {
            let (rest, by) = unflagged(reading@);
            let f = takes(rest, by, group as nat, every);
            lemma_made_capture(first, seq![m0, m1, m2, m3, m4], r, seq![had], rest, by, group as nat, every);
            assert forall|w: World, at: Scope, v: Value, unknown: Value|
                #![trigger worth(w, *of, at, v), capture(v, reading@, every, unknown)]
                worth(w, *of, at, v) && one(v) is Str && has_group(reading@, group as nat, every) && (every
                    ==> each_holds(reading@, v)) implies worth(w, r, at, capture(v, reading@, every, unknown)) by {
                lemma_same_worth(w, *of, had, at, v);
                let out = capture(v, reading@, every, unknown);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(out) by {
                    lemma_captures(w.env, reading@, group as nat, every, v, unknown, inner);
                }
                assert(comes_out(w.env, f, seq![v], out));
                lemma_call_worth(w, r, f, seq![had], at, seq![v], out);
            }
        }
    }
    r
}

/// What a pattern that is one of two readings finds, by the one that the environment takes.
/// `groups` are how many each has, and `opens` the letter cases that a search leaves open.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        opens.0 is None && opens.1 is None ==> forall|w: World, at: Scope, v: Value, unknown: Value|
            #![trigger worth(w, *of, at, v), capture(v, chosen(second(w.env, why.name()), short@, long@), every, unknown)]
            worth(w, *of, at, v) && one(v) is Str && has_group(short@, groups.0 as nat, every) && has_group(
                long@,
                groups.1 as nat,
                every,
            ) && (every ==> each_holds(chosen(second(w.env, why.name()), short@, long@), v)) ==> worth(
                w,
                r,
                at,
                capture(v, chosen(second(w.env, why.name()), short@, long@), every, unknown),
            ),
)]
pub(super) fn found_by_either(
    of: &Term,
    (short, long): (&str, &str),
    groups: (u32, u32),
    every: bool,
    opens: (Option<Choice<Case>>, Option<Choice<Case>>),
    place: ByteSpan,
    why: &Unknown,
) -> Term {
    proof_decl! { let ghost kept = opens.0 is None && opens.1 is None; }
    let first = found_by(of, short, groups.0, every, opens.0, place);
    let last = found_by(of, long, groups.1, every, opens.1, place);
    proof_decl! { let ghost (a, b) = (first, last); }
    let r = Term::open(why, first, last);
    proof! {
        if kept {
            assert forall|w: World, at: Scope, v: Value, unknown: Value|
                #![trigger worth(w, *of, at, v), capture(v, chosen(second(w.env, why.name()), short@, long@), every, unknown)]
                worth(w, *of, at, v) && one(v) is Str && has_group(short@, groups.0 as nat, every) && has_group(
                    long@,
                    groups.1 as nat,
                    every,
                ) && (every ==> each_holds(chosen(second(w.env, why.name()), short@, long@), v)) implies worth(
                    w,
                    r,
                    at,
                    capture(v, chosen(second(w.env, why.name()), short@, long@), every, unknown),
                ) by {
                let out = capture(v, chosen(second(w.env, why.name()), short@, long@), every, unknown);
                if second(w.env, why.name()) {
                    assert(out == capture(v, long@, every, unknown));
                } else {
                    assert(out == capture(v, short@, every, unknown));
                }
                lemma_either(w, r, *why, a, b, at, out);
            }
        }
    }
    r
}

/// A text with another for each match of a pattern that is one of two readings. `what` is
/// that pattern without the `(?i)` that both or neither start with (`flagged`), and `open`
/// the letter case that a search leaves open.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        open is None ==> forall|w: World, at: Scope, v: Value, reading: Text, unknown: Value|
            #![trigger worth(w, *of, at, v), replace(v, reading, new@, unknown)]
            worth(w, *of, at, v) && one(v) is Str && replaces(reading, new@) && worth(w, what, at, Value::Str(
                unflagged(reading).0,
            )) && flagged == "(?i)"@.is_prefix_of(reading) ==> worth(w, r, at, replace(v, reading, new@, unknown)),
)]
pub(super) fn swapped_by(
    of: &Term,
    what: Term,
    flagged: bool,
    new: &str,
    open: Option<Choice<Case>>,
    place: ByteSpan,
) -> Term {
    let with = replacement(new);
    let value = of.again();
    let text = Term::text(with.as_str());
    proof_decl! { let ghost bare_text = text; }
    let by = text.at(place, &[]);
    proof_decl! {
        let ghost (had, sought, put, kept) = (value, what, by, open is None);
        let ghost case_by = if flagged { Case::Simple } else { Case::Exact };
    }
    let case = if flagged {
        Choice::of(Case::Simple)
    } else {
        match open {
            Some(case) => case,
            None => Choice::of(Case::Exact),
        }
    };
    let args = vec![value, what, by];
    proof! {
        assert(args@ =~= seq![had, sought, put]);
        letters!["replace" "dialect" "case" "call" "args" "at" "via"];
    }
    let bare = Term::call("replace", args);
    let made = bare.at(place, &[]);
    proof_decl! { let ghost first = made; }
    let made = made.with("dialect", Dialect::Re2);
    proof_decl! { let ghost m = made; }
    let r = made.with("case", case);
    proof! {
        if kept {
            let args = seq![had, sought, put];
            lemma_made_swap(first, m, r, args, case_by);
            assert forall|w: World, at: Scope, v: Value, reading: Text, unknown: Value|
                #![trigger worth(w, *of, at, v), replace(v, reading, new@, unknown)]
                worth(w, *of, at, v) && one(v) is Str && replaces(reading, new@) && worth(w, what, at, Value::Str(
                    unflagged(reading).0,
                )) && flagged == "(?i)"@.is_prefix_of(reading) implies worth(w, r, at, replace(v, reading, new@, unknown)) by {
                lemma_same_worth(w, *of, had, at, v);
                lemma_text_worth(w, bare_text, at, with@);
                lemma_placed_worth(w, put, bare_text, at, Value::Str(with@));
                let own = seq![v, Value::Str(unflagged(reading).0), Value::Str(template(new@))];
                assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], at, own[i]) by {}
                let out = replace(v, reading, new@, unknown);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, swaps(case_by), own, false, inner) == Ok::<Value, Stop>(out) by {
                    lemma_swaps(w.env, v, reading, new@, unknown, inner);
                }
                assert(comes_out(w.env, swaps(case_by), own, out));
                lemma_call_worth(w, r, swaps(case_by), args, at, own, out);
            }
        }
    }
    r
}
