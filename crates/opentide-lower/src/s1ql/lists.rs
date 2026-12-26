//! The functions of arrays and those that make one, the edges of a query's time range,
//! and a part of a hundred.
//!
//! What is proved: each gives what `meaning::of_array` says of the values of its
//! arguments.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Function, Literal, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term as value_of_term, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Fraction, NoMatch, OnFail, Quotient, Word as _};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::calls::{
    closed_off, comes, lemma_comes, lemma_core, lemma_named, lemma_names, named,
};
use super::calls::{characters, of_count, written_int, written_text};
use super::kind::{width, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::shared::inner;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
use crate::form::{Choice, Constant, Duration, Term, int};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, call_json, each, open_json, put_in, says_term, terms_say};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, there, true_when, worth};

verus! {

/// Whether a term has the value, where there is one, and is where there is one.
pub open spec fn gave(w: World, r: Option<Term>, at: Scope, v: Option<Value>) -> bool {
    match (r, v) {
        (Some(made), Some(v)) => worth(w, made, at, v),
        (None, None) => true,
        _ => false,
    }
}

/// Whether each argument is a literal, and none of them null.
spec fn listable(args: Seq<Part>) -> bool {
    forall|i: int|
        0 <= i < args.len() ==> ((#[trigger] args[i]).says matches Says::Literal(of)
            && meaning::written(of) is Some && !(of is Null))
}

/// The cast that gives a time, or a length of time, in units of so many nanoseconds.
spec fn in_units_of(unit: int) -> means::Function {
    means::Function::Cast {
        to: opentide_semantics::words::Kind::Int,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: Some(unit),
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// The time of the start of the run's time range, or of its end.
spec fn edge_of(w: World, start: bool) -> Value {
    time_or_missing(
        if start {
            w.run.start
        } else {
            w.run.end
        },
    )
}

/// How long the run's time range is.
spec fn span_of(w: World) -> Value {
    meaning::core(w.env, means::Function::Subtract, seq![edge_of(w, false), edge_of(w, true)])
}

/// The start of the run's time range, or its end.
proof fn lemma_edge_gives(w: World, start: bool, at: Scope)
    ensures
        gives(
            w,
            if start {
                means::Term::Start
            } else {
                means::Term::End
            },
            at,
            edge_of(w, start),
        ),
{
    reveal(gives);
    let x = if start {
        means::Term::Start
    } else {
        means::Term::End
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (value_of_term(
        w,
        x,
        here,
    ) matches Ok(u) && u == edge_of(w, start)) by {
        reveal(value_of_term);
    }
}

/// The call of a cast to a whole number with a unit, as it is written, is read as it.
proof fn lemma_units_made(
    first: formal::Json,
    middle: formal::Json,
    r: formal::Json,
    args: formal::Json,
    unit: Duration,
    x: means::Term,
)
    requires
        first == call_json("cast"@, args),
        put_in(first, "to"@, opentide_semantics::words::Kind::Int.formal(), middle),
        put_in(middle, "unit"@, unit.formal(), r),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == in_units_of(
            unit.0 as int,
        ),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("to");
    reveal_strlit("unit");
    reveal_strlit("on_fail");
    reveal_strlit("fraction");
    let to = opentide_semantics::words::Kind::Int;
    lemma_calls("cast"@, args);
    lemma_option(first, "cast"@, args, "to"@, to.formal(), middle);
    lemma_option(middle, "cast"@, args, "unit"@, unit.formal(), r);
    to.lemma_reads();
    let n = unit.0 as int;
    lemma_length(n);
    assert(form::a_duration(unit.formal()) == Some(n)) by {
        reveal(form::a_duration);
    }
    let deep = lemma_called(r, "cast"@, args, x);
    reveal(form::function_form);
    reveal(form::cast_form);
}

/// The division that gives a real.
spec fn real_quotient() -> means::Function {
    means::Function::Divide { result: means::Choice::Set(Quotient::Real) }
}

/// The call of it, as it is written, is read as it.
proof fn lemma_quotient_made(first: formal::Json, r: formal::Json, args: formal::Json, x: means::Term)
    requires
        first == call_json("divide"@, args),
        put_in(first, "result"@, formal::Json::Str("real"@), r),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == real_quotient(),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("divide");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("result");
    reveal_strlit("real");
    reveal_strlit("floor");
    lemma_calls("divide"@, args);
    lemma_option(first, "divide"@, args, "result"@, formal::Json::Str("real"@), r);
    let deep = lemma_called(r, "divide"@, args, x);
    reveal(form::function_form);
    reveal(form::divide_form);
    assert("real"@.len() != "truncate"@.len() && "real"@.len() != "floor"@.len());
    lemma_word(Quotient::Real, formal::Json::Str("real"@));
}

/// A list that has none in it has 0 elements, and what is not there has no number of
/// them.
proof fn lemma_size_of_none(e: Env)
    ensures
        meaning::core(e, means::Function::Size, seq![Value::Missing]) == Value::Missing,
        meaning::core(e, means::Function::Size, seq![Value::List(Seq::empty())]) == Value::Int(0),
{
    reveal(call);
    reveal(opentide_semantics::function::function);
}

/// A `capture` of every match, with the options that the lowering writes, is read as it.
proof fn lemma_capture_made(
    made: Seq<formal::Json>,
    args: formal::Json,
    pattern: Text,
    case: formal::Json,
    group: int,
    none: formal::Json,
    most: Option<u32>,
    r: formal::Json,
    x: means::Term,
)
    requires
        made.len() == 7,
        made[0] == call_json("capture"@, args),
        put_in(made[0], "pattern"@, formal::Json::Str(pattern), made[1]),
        put_in(made[1], "dialect"@, formal::Json::Str("java"@), made[2]),
        put_in(made[2], "case"@, case, made[3]),
        put_in(made[3], "group"@, formal::Json::Int(group), made[4]),
        put_in(made[4], "all"@, formal::Json::Bool(true), made[5]),
        put_in(made[5], "no_match"@, none, made[6]),
        match most {
            Some(n) => put_in(made[6], "max"@, formal::Json::Int(n as int), r),
            None => r == made[6],
        },
        group >= 0,
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && form::option::<Case>(
            case,
        ) is Some && form::option::<NoMatch>(none) is Some && f == (means::Function::Capture {
            pattern,
            flags: Seq::empty(),
            dialect: means::Choice::Set(Dialect::Java),
            case: form::option::<Case>(case)->0,
            group: Some(means::CaptureGroup::Number(group as nat)),
            no_match: form::option::<NoMatch>(none)->0,
            all: means::Choice::Set(true),
            max: match most {
                Some(n) => Some(means::Choice::Set(n as nat)),
                None => None,
            },
        }),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("pattern");
    reveal_strlit("dialect");
    reveal_strlit("flags");
    reveal_strlit("case");
    reveal_strlit("group");
    reveal_strlit("all");
    reveal_strlit("no_match");
    reveal_strlit("max");
    reveal_strlit("java");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    lemma_calls("capture"@, args);
    lemma_option(made[0], "capture"@, args, "pattern"@, formal::Json::Str(pattern), made[1]);
    lemma_option(made[1], "capture"@, args, "dialect"@, formal::Json::Str("java"@), made[2]);
    lemma_option(made[2], "capture"@, args, "case"@, case, made[3]);
    lemma_option(made[3], "capture"@, args, "group"@, formal::Json::Int(group), made[4]);
    lemma_option(made[4], "capture"@, args, "all"@, formal::Json::Bool(true), made[5]);
    lemma_option(made[5], "capture"@, args, "no_match"@, none, made[6]);
    if let Some(n) = most {
        lemma_option(made[6], "capture"@, args, "max"@, formal::Json::Int(n as int), r);
    }
    let deep = lemma_called(r, "capture"@, args, x);
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Java.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    assert(get(r, "flags"@) is None);
    if most is Some {
        reveal(form::count);
    }
}

/// What a pattern gives where nothing matches, which is open: nothing, or an empty list.
proof fn lemma_open_no_match(why: Unknown, c: means::Choice<NoMatch>)
    requires
        form::option::<NoMatch>(
            open_json(
                why,
                formal::Json::List(
                    seq![formal::Json::Str("missing"@), formal::Json::Str("empty"@)],
                ),
            ),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                NoMatch::Empty
            } else {
                NoMatch::Missing
            },
{
    reveal_strlit("open");
    reveal_strlit("id");
    reveal_strlit("reason");
    reveal_strlit("missing");
    reveal_strlit("empty");
    let a = formal::Json::Str("missing"@);
    let b = formal::Json::Str("empty"@);
    assert("missing"@.len() != "empty"@.len());
    let j = open_json(why, formal::Json::List(seq![a, b]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    lemma_word(NoMatch::Missing, a);
    lemma_word(NoMatch::Empty, b);
}

/// A `capture` gives the same where its two open options are taken alike.
proof fn lemma_capture_core(e: Env, f: means::Function, g: means::Function, values: Seq<Value>)
    requires
        f matches means::Function::Capture { pattern, flags, dialect, case, group, no_match, all, max },
        g == (means::Function::Capture {
            pattern: f->Capture_pattern,
            flags: f->Capture_flags,
            dialect: f->Capture_dialect,
            case: g->Capture_case,
            group: f->Capture_group,
            no_match: g->Capture_no_match,
            all: f->Capture_all,
            max: f->Capture_max,
        }),
        taken(e, f->Capture_case) == taken(e, g->Capture_case),
        taken(e, f->Capture_no_match) == taken(e, g->Capture_no_match),
    ensures
        comes(e, f, values, meaning::core(e, g, values)),
{
    reveal(call);
    reveal(opentide_semantics::function::function);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Fate::<Value>::Ok(meaning::core(e, g, values)) by {
        let none = |i: int, v: Value| Fate::<Value>::Ok(Value::Missing);
        assert(call(e, g, values, false, none) is Ok);
        assert(call(e, f, values, false, inner) == call(e, g, values, false, none));
    }
}

} // verus!

/// The character so many after a place, or a space past the end.
#[verus_spec(r =>
    requires
        i < of@.len(),
    ensures
        r == if i + k < of@.len() {
            of@[i + k]
        } else {
            ' '
        },
)]
fn after(of: &[char], i: usize, k: usize) -> char {
    if k < of.len() - i { of[i + k] } else { ' ' }
}

/// Whether a pattern has a group: a parenthesis that a backslash does not escape, that
/// is in no class, and that does not begin with `(?` but for a named group.
#[verus_spec(r => ensures r == (meaning::groups(of@, false) > 0))]
fn has_group(of: &str) -> bool {
    let letters = characters(of);
    let mut i = 0;
    let mut class = false;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == of@,
            (meaning::groups(of@, false) > 0) == (meaning::groups(of@.skip(i as int), class) > 0),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        proof! {
            let rest = of@.skip(i as int);
            assert(rest.len() == of@.len() - i && rest[0] == of@[i as int]);
            assert(rest.skip(1) =~= of@.skip(i + 1));
            if i + 2 <= of@.len() {
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
        }
        let c = letters[i];
        if c == '\\' {
            if letters.len() - i == 1 {
                return false;
            }
            i += 2;
        } else if c == '[' {
            class = true;
            i += 1;
        } else if c == ']' {
            class = false;
            i += 1;
        } else {
            if c == '(' && !class {
                let (one, two, three) = (
                    after(letters.as_slice(), i, 1),
                    after(letters.as_slice(), i, 2),
                    after(letters.as_slice(), i, 3),
                );
                if one != '?' || two == '<' && three != '=' && three != '!' && letters.len() - i > 3 {
                    return true;
                }
            }
            i += 1;
        }
    }
    proof! { assert(of@.skip(i as int) =~= Seq::empty()); }
    false
}

/// Whether a text has letters, of any alphabet.
// unproved(library): Unicode's letters, as the standard library has them
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::has_letters(of@))]
fn has_letters(of: &str) -> bool {
    of.chars().any(char::is_alphabetic)
}

/// Whether a character is one of these.
#[verus_spec(r => ensures r == of@.contains(c))]
fn among_these(c: char, of: &[char]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != c,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a text splits as it is written: with no sign of a regular expression.
#[verus_spec(r => ensures r == meaning::plain_between(of@))]
fn splits_as_written(of: &str) -> bool {
    let letters = characters(of);
    // The characters that have a meaning in a regular expression.
    let signs = characters(".*+?()[]{}|^$\\");
    proof! {
        reveal_strlit(".*+?()[]{}|^$\\");
        assert(signs@ == ".*+?()[]{}|^$\\"@);
    }
    if letters.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == of@,
            signs@ == ".*+?()[]{}|^$\\"@,
            forall|k: int| 0 <= k < i ==> !(".*+?()[]{}|^$\\"@.contains(#[trigger] of@[k])),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        if among_these(letters[i], signs.as_slice()) {
            proof! { assert(".*+?()[]{}|^$\\"@.contains(of@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each argument is a literal, and none of them null.
#[verus_spec(r => ensures r == listable(args@))]
fn literals(args: &[Part]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|k: int| 0 <= k < i ==> ((#[trigger] args@[k]).says matches Says::Literal(of)
                && meaning::written(of) is Some && !(of is Null)),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        match &args[i].says {
            Says::Literal(of) if !matches!(of, Literal::Null) && written(of).is_some() => {}
            _ => {
                proof! {
                    assert(!(args@[i as int].says matches Says::Literal(of)
                        && meaning::written(of) is Some && !(of is Null)));
                }
                return false;
            }
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A call without options of some terms, at its place.
    #[verus_spec(r =>
        requires
            named(name@) is Some,
            closed_off(named(name@)->0),
        ensures
            forall|w: World, here: Scope, vs: Seq<Value>|
                #[trigger] all_worth(w, of@, here, vs) ==> worth(w, r, here, meaning::core(w.env, named(name@)->0, vs)),
    )]
    fn applied(&self, name: &str, of: Vec<Term>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of@; }
        let call = Term::call(name, of);
        proof_decl! { let ghost made = call; }
        let r = term(self.s, call, at);
        proof! {
            assert forall|w: World, here: Scope, vs: Seq<Value>|
                #[trigger] all_worth(w, given, here, vs) implies worth(w, r, here, meaning::core(w.env, named(name@)->0, vs)) by {
                let f = named(name@)->0;
                let u = meaning::core(w.env, f, vs);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && terms_say(each(given), xs) && comes(w.env, g, vs, u)) by {
                    assert(says_term(made.formal(), x));
                    lemma_named(name@, each(given), x->Call_0);
                    lemma_core(w.env, f, f, vs);
                }
                lemma_comes(w, r, given, here, vs, u);
            }
        }
        r
    }

    /// A value as a whole number of units of so many nanoseconds.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v)
                ==> worth(w, r, here, meaning::core(w.env, in_units_of(unit.0 as int), seq![v])),
    )]
    fn units(&self, of: Term, unit: Duration, at: ByteSpan) -> Term {
        let args = vec![of];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("cast", args);
        proof_decl! { let ghost start = first; }
        let second = first.with("to", "int");
        proof_decl! { let ghost middle = second; }
        let made = second.with("unit", unit);
        proof_decl! { let ghost written = made; }
        let r = term(self.s, made, at);
        proof! {
            reveal_strlit("int");
            assert("int".formal() == opentide_semantics::words::Kind::Int.formal());
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v)
                implies worth(w, r, here, meaning::core(w.env, in_units_of(unit.0 as int), seq![v])) by {
                let g = in_units_of(unit.0 as int);
                let vals = seq![v];
                let u = meaning::core(w.env, g, vals);
                assert(worth(w, given[0], here, vals[0]));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vals, u)) by {
                    assert(says_term(written.formal(), x));
                    lemma_units_made(start.formal(), middle.formal(), written.formal(), each(given), unit, x);
                    lemma_core(w.env, g, g, vals);
                }
                lemma_comes(w, r, given, here, vals, u);
            }
        }
        r
    }

    /// The start of the run's time range, or its end.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope| #[trigger] worth(w, r, here, edge_of(w, start)),
    )]
    fn end_of_run(&self, start: bool, at: ByteSpan) -> Term {
        let edge = Term::edge(start);
        proof_decl! { let ghost made = edge; }
        let r = term(self.s, edge, at);
        proof! {
            assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, edge_of(w, start)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, edge_of(w, start)) by {
                    assert(says_term(made.formal(), x));
                    lemma_edge_gives(w, start, here);
                }
            }
        }
        r
    }

    /// `querystart()`, `queryend()` and `queryspan()`, in the unit given.
    #[verus_spec(r =>
        requires
            f is Start || f is End || f is Span,
        ensures
            forall|q: Asked, w: World, here: Scope|
                #[trigger] self.fits(q, w, here) ==> gave(w, r, here, meaning::edge(q, f, args@)),
    )]
    fn edge(&self, f: Function, args: &[Part], at: ByteSpan) -> Option<Term> {
        let unit = if args.is_empty() {
            Duration(1)
        } else if args.len() == 1 {
            width(written_text(&args[0])?)?
        } else {
            return None;
        };
        let of = match f {
            Function::Start => self.end_of_run(true, at),
            Function::End => self.end_of_run(false, at),
            _ => {
                let both = vec![self.end_of_run(false, at), self.end_of_run(true, at)];
                proof_decl! { let ghost given = both@; }
                proof! { lemma_names(); }
                let r = self.applied("subtract", both, at);
                proof! {
                    assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, span_of(w)) by {
                        let vs = seq![edge_of(w, false), edge_of(w, true)];
                        assert(worth(w, given[0], here, vs[0]));
                        assert(worth(w, given[1], here, vs[1]));
                        assert(all_worth(w, given, here, vs));
                    }
                }
                r
            }
        };
        proof_decl! { let ghost edge = of; }
        let r = self.units(of, unit, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here)
                implies (meaning::edge(q, f, args@) matches Some(v) && worth(w, r, here, v)) by {
                let v = match f {
                    Function::Start => edge_of(w, true),
                    Function::End => edge_of(w, false),
                    _ => span_of(w),
                };
                assert(worth(w, edge, here, v));
            }
        }
        Some(r)
    }

    /// `a / b`, as a real.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, u: Value, v: Value|
                #![trigger worth(w, a, here, u), worth(w, *b, here, v)]
                worth(w, a, here, u) && worth(w, *b, here, v)
                    ==> worth(w, r, here, meaning::core(w.env, real_quotient(), seq![u, v])),
    )]
    fn quotient(&self, a: Term, b: &Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost top = a; }
        let args = vec![a, b.again()];
        proof_decl! { let ghost given = args@; }
        let call = Term::call("divide", args);
        proof_decl! { let ghost first = call; }
        let made = call.with("result", "real");
        proof_decl! { let ghost written = made; }
        let r = term(self.s, made, at);
        proof! {
            reveal_strlit("real");
            assert("real".formal() == formal::Json::Str("real"@));
            assert forall|w: World, here: Scope, u: Value, v: Value|
                #![trigger worth(w, top, here, u), worth(w, *b, here, v)]
                worth(w, top, here, u) && worth(w, *b, here, v)
                implies worth(w, r, here, meaning::core(w.env, real_quotient(), seq![u, v])) by {
                let vals = seq![u, v];
                let g = real_quotient();
                let out = meaning::core(w.env, g, vals);
                assert(worth(w, given[0], here, vals[0]));
                assert(worth(w, given[1], here, vals[1]));
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
                t matches means::Term::Call(h, xs, false) && terms_say(each(given), xs) && comes(w.env, h, vals, out)) by {
                    assert(says_term(written.formal(), t));
                    lemma_quotient_made(first.formal(), written.formal(), each(given), t);
                    lemma_core(w.env, g, g, vals);
                }
                lemma_comes(w, r, given, here, vals, out);
            }
        }
        r
    }

    /// The first value as a part of a hundred of the second: `100 * x / the sum`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *x, here, u), worth(w, *sum, here, v)]
                self.fits(q, w, here) && worth(w, *x, here, u) && worth(w, *sum, here, v)
                    ==> worth(w, r, here, meaning::percent(q.env, seq![u, v])),
    )]
    fn percent(&self, x: &Term, sum: &Term, at: ByteSpan) -> Term {
        let hundred = self.constant(Constant::Int(100), at);
        proof_decl! { let ghost all = hundred; }
        let of = vec![hundred, x.again()];
        proof_decl! { let ghost factors = of@; }
        proof! { lemma_names(); }
        let product = self.applied("multiply", of, at);
        proof_decl! { let ghost times = product; }
        let r = self.quotient(product, sum, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *x, here, u), worth(w, *sum, here, v)]
                self.fits(q, w, here) && worth(w, *x, here, u) && worth(w, *sum, here, v)
                implies worth(w, r, here, meaning::percent(q.env, seq![u, v])) by {
                let fs = seq![Value::Int(100), u];
                assert(worth(w, all, here, fs[0]));
                assert(worth(w, factors[0], here, fs[0]));
                assert(worth(w, factors[1], here, fs[1]));
                assert(all_worth(w, factors, here, fs));
                let p = meaning::core(w.env, means::Function::Multiply, fs);
                assert(worth(w, times, here, p));
                assert(u == seq![u, v][0] && v == seq![u, v][1]);
            }
        }
        r
    }

    /// `sum(list)` and `mean(list)`: over the numbers of the list, `NaN` where one is no
    /// number. The sum of none is 0.
    #[verus_spec(r =>
        requires
            f is ListSum || f is ListMean,
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                    ==> worth(w, r, here, meaning::over_numbers(q.env, f, v)),
    )]
    fn summed(&self, f: Function, list: &Term, at: ByteSpan) -> Term {
        let mean = matches!(f, Function::ListMean);
        let own = list.again();
        proof_decl! { let ghost held = own; }
        let of_shared = self.share(own, "$list", at);
        proof_decl! { let ghost shared = of_shared; }
        let first_read = of_shared.read.again();
        proof_decl! { let ghost first_term = first_read; }
        let there_is = present(self.s, first_read, at);
        let one = vec![of_shared.read.again()];
        let two = vec![of_shared.read.again()];
        proof_decl! { let ghost (added, counted) = (one@, two@); }
        proof! { lemma_names(); }
        let sum = self.applied("list_sum", one, at);
        let size = self.applied("size", two, at);
        proof_decl! { let ghost (total, count) = (sum, size); }
        let (value, none) = if mean {
            (self.quotient(sum, &size, at), self.constant(Constant::Missing, at))
        } else {
            (sum, size)
        };
        proof_decl! { let ghost (of_them, of_none) = (value, none); }
        let number = self.or_nan(value, at);
        proof_decl! { let ghost or_not = number; }
        let chosen = self.choose(there_is, number, none, at);
        proof_decl! { let ghost (when, picked) = (there_is, chosen); }
        let r = self.unshare(of_shared, chosen, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                implies worth(w, r, here, meaning::over_numbers(q.env, f, v)) by {
                let within = inner(shared, here, v);
                assert(worth(w, held, here, v));
                assert(worth(w, shared.whole(), here, v) && worth(w, shared.read, within, v));
                assert(worth(w, first_term, within, v));
                assert(worth(w, added[0], within, v) && worth(w, counted[0], within, v));
                assert(all_worth(w, added, within, seq![v]));
                assert(all_worth(w, counted, within, seq![v]));
                let s = meaning::core(w.env, means::Function::ListSum, seq![v]);
                let n = meaning::core(w.env, means::Function::Size, seq![v]);
                assert(worth(w, total, within, s));
                assert(worth(w, count, within, n));
                reveal_strlit("$list");
                assert(self.fits(q, w, within));
                lemma_size_of_none(w.env);
                let ratio = meaning::core(w.env, real_quotient(), seq![s, n]);
                let found = if mean { ratio } else { s };
                assert(worth(w, of_them, within, found));
                assert(worth(w, of_none, within, if mean { Value::Missing } else { n }));
                assert(true_when(w, when, within, there(v)));
                assert(worth(w, or_not, within, meaning::or_nan(found)));
                assert(worth(w, picked, within, if there(v) {
                    meaning::or_nan(found)
                } else if mean {
                    Value::Missing
                } else {
                    n
                }));
            }
        }
        r
    }

    /// `to_string(list)` and `to_string(list, between)`, with `,` where no text is given.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Join, args@, vs)),
    )]
    fn joined_list(&self, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        if args.len() == 2 {
            written_text(&args[1])?;
            return of_count("join", 2, args, terms);
        }
        if args.len() != 1 {
            return None;
        }
        let between = self.text(",", at);
        proof_decl! { let ghost comma = between; }
        let of = vec![terms[0].again(), between];
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let r = self.applied("join", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies worth(w, r, here, meaning::core(w.env, means::Function::Join, seq![vs[0], Value::Str(","@)])) by {
                let values = seq![vs[0], Value::Str(","@)];
                assert(worth(w, terms@[0], here, vs[0]));
                assert(worth(w, given[0], here, values[0]));
                assert(worth(w, comma, here, values[1]));
                assert(all_worth(w, given, here, values));
            }
        }
        Some(r)
    }

    /// `slice(list, from)` and `slice(list, from, to)`: both ends counted from the
    /// start, or only the first given.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Slice, args@, vs)),
    )]
    fn slice(&self, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        let (from, count) = if args.len() == 2 {
            (written_int(&args[1])?, None)
        } else if args.len() == 3 {
            let (from, to) = (written_int(&args[1])?, written_int(&args[2])?);
            if from < 0 || to < 0 {
                return None;
            }
            (from, Some(if to < from { 0 } else { to - from }))
        } else {
            return None;
        };
        let start = self.constant(Constant::Int(from), at);
        proof_decl! { let ghost first = start; }
        let mut of = vec![terms[0].again(), start];
        if let Some(count) = count {
            of.push(self.constant(Constant::Int(count), at));
        }
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let r = self.applied("slice", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies (meaning::of_array(q, Function::Slice, args@, vs) matches Some(v) && worth(w, r, here, v)) by {
                let rest: Seq<Value> = match count {
                    Some(n) => seq![Value::Int(n as int)],
                    None => Seq::empty(),
                };
                let values = seq![vs[0], Value::Int(from as int)] + rest;
                assert(worth(w, terms@[0], here, vs[0]));
                assert(worth(w, given[0], here, values[0]));
                assert(worth(w, given[1], here, values[1]));
                if count is Some {
                    assert(worth(w, given[2], here, values[2]));
                }
                assert(all_worth(w, given, here, values));
            }
        }
        Some(r)
    }

    /// `split(x, between)`, and with the most it gives: at a text with no sign of a
    /// regular expression, and none whose letters may be of either case.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Split(exact), args@, vs)),
    )]
    fn split(&self, exact: bool, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        if args.len() != 2 && args.len() != 3 {
            return None;
        }
        let between = written_text(&args[1])?;
        if !splits_as_written(between) || (!exact && has_letters(between)) {
            return None;
        }
        let most = if args.len() == 2 {
            None
        } else {
            let most = written_int(&args[2])?;
            if most < 0 {
                return None;
            }
            Some(most)
        };
        let text = self.text(between, at);
        proof_decl! { let ghost said = text; }
        let of = vec![terms[0].again(), text];
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let all = self.applied("split", of, at);
        proof_decl! { let ghost split = all; }
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies worth(w, split, here, meaning::core(w.env, means::Function::Split, seq![vs[0], Value::Str(between@)])) by {
                let values = seq![vs[0], Value::Str(between@)];
                assert(worth(w, terms@[0], here, vs[0]));
                assert(worth(w, given[0], here, values[0]));
                assert(worth(w, said, here, values[1]));
                assert(all_worth(w, given, here, values));
            }
        }
        let Some(most) = most else {
            return Some(all);
        };
        let first = self.constant(Constant::Int(0), at);
        let count = self.constant(Constant::Int(most), at);
        proof_decl! { let ghost (zero, end) = (first, count); }
        let of = vec![all, first, count];
        proof_decl! { let ghost cut = of@; }
        let r = self.applied("slice", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies (meaning::of_array(q, Function::Split(exact), args@, vs) matches Some(v) && worth(w, r, here, v)) by {
                let parts = meaning::core(w.env, means::Function::Split, seq![vs[0], Value::Str(between@)]);
                let values = seq![parts, Value::Int(0), Value::Int(most as int)];
                assert(worth(w, split, here, parts));
                assert(worth(w, cut[0], here, values[0]));
                assert(worth(w, zero, here, values[1]));
                assert(worth(w, end, here, values[2]));
                assert(all_worth(w, cut, here, values));
            }
        }
        Some(r)
    }

    /// `extract_matches(x, pattern)`, and with the most it gives: every match, its
    /// first group where the pattern has one.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Matches(exact), args@, vs)),
    )]
    fn matches(&self, exact: bool, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        if args.len() != 2 && args.len() != 3 {
            return None;
        }
        let pattern = written_text(&args[1])?;
        let most = if args.len() == 2 {
            None
        } else {
            let most = written_int(&args[2])?;
            if most <= 0 {
                return None;
            }
            Some(u32::try_from(most).ok()?)
        };
        #[expect(clippy::bool_to_int_with_if, reason = "Verus specifies no From<bool>")]
        let group: i64 = if has_group(pattern) { 1 } else { 0 };
        let why = self.unknown("no-match");
        let none = Choice::open(&why, "missing", "empty");
        proof_decl! { let ghost nothing = none.formal(); }
        let case = self.folding(exact);
        proof_decl! { let ghost cased = case.formal(); }
        let of = vec![terms[0].again()];
        proof_decl! { let ghost given = of@; }
        let called = Term::call("capture", of);
        proof_decl! { let ghost m0 = called.formal(); }
        let called = called.with("pattern", pattern);
        proof_decl! { let ghost m1 = called.formal(); }
        let called = called.with("dialect", "java");
        proof_decl! { let ghost m2 = called.formal(); }
        let called = called.with("case", case);
        proof_decl! { let ghost m3 = called.formal(); }
        let called = called.with("group", int(group));
        proof_decl! { let ghost m4 = called.formal(); }
        let called = called.with("all", true);
        proof_decl! { let ghost m5 = called.formal(); }
        let called = called.with("no_match", none);
        proof_decl! { let ghost m6 = called.formal(); }
        let made = match most {
            Some(most) => called.with("max", most),
            None => called,
        };
        proof_decl! { let ghost written = made.formal(); }
        let r = term(self.s, made, at);
        proof! {
            reveal_strlit("java");
            reveal_strlit("missing");
            reveal_strlit("empty");
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies (meaning::of_array(q, Function::Matches(exact), args@, vs) matches Some(v) && worth(w, r, here, v)) by {
                let g = means::Function::Capture {
                    pattern: pattern@,
                    flags: Seq::empty(),
                    dialect: means::Choice::Set(Dialect::Java),
                    case: means::Choice::Set(meaning::case_of(q, exact)),
                    group: Some(means::CaptureGroup::Number(group as nat)),
                    no_match: means::Choice::Set(
                        if meaning::other(q, "no-match"@) {
                            NoMatch::Empty
                        } else {
                            NoMatch::Missing
                        },
                    ),
                    all: means::Choice::Set(true),
                    max: match most {
                        Some(n) => Some(means::Choice::Set(n as nat)),
                        None => None,
                    },
                };
                let vals = seq![vs[0]];
                let u = meaning::core(w.env, g, vals);
                assert(worth(w, terms@[0], here, vs[0]));
                assert(worth(w, given[0], here, vals[0]));
                assert(why.name() == open_name(q, "no-match"@));
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
                t matches means::Term::Call(h, xs, false) && terms_say(each(given), xs) && comes(w.env, h, vals, u)) by {
                    assert(says_term(written, t));
                    lemma_capture_made(seq![m0, m1, m2, m3, m4, m5, m6], each(given), pattern@, cased, group as int, nothing, most, written, t);
                    let c = form::option::<Case>(cased)->0;
                    assert(taken(w.env, c) == meaning::case_of(q, exact));
                    let n = form::option::<NoMatch>(nothing)->0;
                    lemma_open_no_match(why, n);
                    lemma_capture_core(w.env, t->Call_0, g, vals);
                }
                lemma_comes(w, r, given, here, vals, u);
            }
        }
        Some(r)
    }

    /// A function of an array, or one that makes an array.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, f, args@, vs)),
    )]
    pub fn of_array(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Term> {
        proof! { lemma_names(); }
        match f {
            Function::Start | Function::End | Function::Span => self.edge(f, args, at),
            Function::Percent => {
                if args.len() != 2 {
                    return None;
                }
                let r = self.percent(&terms[0], &terms[1], at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                        #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                        self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                        implies worth(w, r, here, meaning::percent(q.env, vs)) by {
                        assert(worth(w, terms@[0], here, vs[0]));
                        assert(worth(w, terms@[1], here, vs[1]));
                        assert(vs =~= seq![vs[0], vs[1]]);
                    }
                }
                Some(r)
            }
            Function::List => {
                if !literals(args) {
                    return None;
                }
                of_count("list", args.len(), args, terms)
            }
            Function::Size => of_count("size", 1, args, terms),
            Function::Distinct => of_count("list_distinct", 1, args, terms),
            Function::Sorted => of_count("list_sort", 1, args, terms),
            Function::Get => of_count("get", 2, args, terms),
            Function::Concat => of_count("list_concat", 2, args, terms),
            Function::FromJson => of_count("parse_json", 1, args, terms),
            Function::ToJson => of_count("to_json", 1, args, terms),
            Function::ListSum | Function::ListMean => {
                if args.len() != 1 {
                    return None;
                }
                let r = self.summed(f, &terms[0], at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                        #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                        self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                        implies worth(w, r, here, meaning::over_numbers(q.env, f, vs[0])) by {
                        assert(worth(w, terms@[0], here, vs[0]));
                    }
                }
                Some(r)
            }
            Function::Matches(exact) => self.matches(exact, args, terms, at),
            Function::Join => self.joined_list(args, terms, at),
            Function::Slice => self.slice(args, terms, at),
            Function::Split(exact) => self.split(exact, args, terms, at),
            _ => None,
        }
    }
}
