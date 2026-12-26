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
use opentide_semantics::env::{Fate, Scope};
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
use opentide_semantics::words::{Fraction, OnFail, Quotient, Word as _};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::calls::{
    closed_off, comes, lemma_comes, lemma_core, lemma_named, lemma_names, named,
};
use super::calls::{characters, copies, of_count, written_int, written_text};
use super::kind::{width, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};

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

} // verus!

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
        let args = vec![product, sum.again()];
        proof_decl! { let ghost given = args@; }
        let call = Term::call("divide", args);
        proof_decl! { let ghost first = call; }
        let made = call.with("result", "real");
        proof_decl! { let ghost written = made; }
        let r = term(self.s, made, at);
        proof! {
            reveal_strlit("real");
            assert("real".formal() == formal::Json::Str("real"@));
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
                let vals = seq![p, v];
                let g = real_quotient();
                let out = meaning::core(w.env, g, vals);
                assert(worth(w, times, here, p));
                assert(worth(w, given[0], here, vals[0]));
                assert(worth(w, given[1], here, vals[1]));
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
                t matches means::Term::Call(h, xs, false) && terms_say(each(given), xs) && comes(w.env, h, vals, out)) by {
                    assert(says_term(written.formal(), t));
                    lemma_quotient_made(first.formal(), written.formal(), each(given), t);
                    lemma_core(w.env, g, g, vals);
                }
                lemma_comes(w, r, given, here, vals, out);
                assert(u == seq![u, v][0] && v == seq![u, v][1]);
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
            Function::Join => self.joined_list(args, terms, at),
            Function::Slice => self.slice(args, terms, at),
            Function::Split(exact) => self.split(exact, args, terms, at),
            _ => None,
        }
    }
}
