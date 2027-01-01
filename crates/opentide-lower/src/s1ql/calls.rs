//! Calls of the functions of one row.
//!
//! What is proved: a call gives what `meaning` says of the values of its arguments. A
//! function that a module does not compute is a box of them.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Function, Literal, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call as runs, function as own_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test as tests_as};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Elements, Fraction, OnFail, Quantor, TextSide};
use vstd::prelude::*;

use super::kind::{bucketed, kind_of, number};
#[cfg(verus_keep_ghost)]
use super::lists::lasting;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::shared::inner;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term, Why, int};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, cases_say, compares, each, lemma_usual, op_says, open_json,
    put_in, says, says_function, says_term, terms_say,
};
use crate::placed::{both, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{lemma_only_tells, lemma_test_comes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_compared, one_meets, plain, second, tells, there, true_when, value_in,
    worth,
};
use crate::words::{Case, Depends, Dialect, Span, Truth};
#[cfg(verus_keep_ghost)]
use crate::words::{Kind as Type, TextUnit};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The whole number that an argument is as written.
#[verus_spec(r =>
    ensures
        meaning::written_int(*of) == match r { Some(n) => Some(n as int), None => None },
)]
pub(super) fn written_int(of: &Part) -> Option<i64> {
    match &of.says {
        Says::Literal(Literal::Number(digits)) => match number(digits) {
            Some(Constant::Int(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The text that an argument is as written.
#[verus_spec(r =>
    ensures
        meaning::written_text(*of) == match r { Some(text) => Some(text@), None => None },
)]
pub(super) fn written_text(of: &Part) -> Option<&str> {
    match &of.says {
        Says::Literal(Literal::Text(text)) => Some(text),
        _ => None,
    }
}

/// The characters of a text.
#[verus_spec(r => ensures r@ == text@)]
pub(super) fn characters(text: &str) -> Vec<char> {
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            out@ == it.seq().take(it.index@ as int),
            it.seq() == text@,
    ))]
    for c in text.chars() {
        out.push(c);
    }
    out
}

/// A replacement as the module writes it.
#[verus_spec(r =>
    ensures
        meaning::replacement(of@) == match r { Some(text) => Some(text@), None => None },
)]
fn replacement(of: &str) -> Option<String> {
    let chars = characters(of);
    let mut out = String::with_capacity(of.len());
    let mut i = 0;
    proof! {
        assert(of@.skip(0) =~= of@);
        if let Some(rest) = meaning::replacement(of@) {
            assert(Seq::<char>::empty() + rest =~= rest);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            chars@ == of@,
            i <= chars@.len(),
            meaning::replacement(of@) == after(out@, meaning::replacement(of@.skip(i as int))),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        let c = chars[i];
        let left = chars.len() - i;
        proof_decl! {
            let ghost before = out@;
            let ghost rest = of@.skip(i as int);
        }
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= of@.skip(i + 1));
            if left > 1 {
                assert(rest[1] == chars@[i + 1]);
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
            if left > 2 {
                assert(rest[2] == chars@[i + 2]);
            }
        }
        if c == '\\' {
            if left < 2 || chars[i + 1] != '$' {
                return None;
            }
            out.push('$');
            out.push('$');
            i += 2;
            proof! { lemma_after(before, seq!['$', '$'], meaning::replacement(of@.skip(i as int))); }
            proof! { assert(out@ =~= before + seq!['$', '$']); }
        } else if c == '$' {
            if left < 2 || !chars[i + 1].is_ascii_digit() {
                return None;
            }
            // Whether `$10` is the tenth group or the first and a 0.
            if left > 2 && chars[i + 2].is_ascii_digit() {
                return None;
            }
            let group = chars[i + 1];
            out.push('$');
            out.push(group);
            i += 2;
            proof! { lemma_after(before, seq!['$', group], meaning::replacement(of@.skip(i as int))); }
            proof! { assert(out@ =~= before + seq!['$', group]); }
        } else {
            out.push(c);
            i += 1;
            proof! { lemma_after(before, seq![c], meaning::replacement(of@.skip(i as int))); }
            proof! { assert(out@ =~= before + seq![c]); }
        }
    }
    proof! {
        assert(of@.skip(i as int) =~= Seq::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    Some(out)
}

/// Copies of some terms.
#[verus_spec(r =>
    ensures
        r@.len() == terms@.len(),
        forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs) ==> all_worth(w, r@, here, vs),
)]
pub(super) fn copies(terms: &[Term]) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= terms@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).formal() == terms@[k].formal(),
        decreases terms@.len() - i,
    ))]
    while i < terms.len() {
        out.push(terms[i].again());
        i += 1;
    }
    proof! {
        assert forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs) implies all_worth(w, out@, here, vs) by {
            assert forall|k: int| 0 <= k < out@.len() implies worth(w, #[trigger] out@[k], here, vs[k]) by {
                assert(worth(w, terms@[k], here, vs[k]));
            }
        }
    }
    out
}

/// A call without options, where there are this many arguments.
#[verus_spec(r =>
    requires
        named(name@) is Some,
    ensures
        r is Some <==> args@.len() == count,
        r matches Some(made) ==> forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs) ==> worth(w, made, here, meaning::core(w.env, named(name@)->0, vs)),
)]
pub(super) fn of_count(name: &str, count: usize, args: &[Part], terms: &[Term]) -> Option<Term> {
    if args.len() != count {
        return None;
    }
    let all = copies(terms);
    proof_decl! { let ghost given = all@; }
    let made = Term::call(name, all);
    proof! {
        assert forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs) implies worth(w, made, here, meaning::core(w.env, named(name@)->0, vs)) by {
            let f = named(name@)->0;
            let u = meaning::core(w.env, f, vs);
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
            x matches means::Term::Call(g, xs, false) && terms_say(each(given), xs) && comes(w.env, g, vs, u)) by {
                lemma_named(name@, each(given), x->Call_0);
                lemma_core(w.env, f, f, vs);
            }
            lemma_comes(w, made, given, here, vs, u);
        }
    }
    Some(made)
}

/// Whether a bound of a `substr` is a whole number that is written, and no negative one.
#[verus_spec(r =>
    requires
        args@.len() > 0,
    ensures
        r == forall|i: int| 1 <= i < args@.len() ==> (meaning::written_int(#[trigger] args@[i]) matches Some(n) && n >= 0),
)]
fn bounds_written(args: &[Part]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= args@.len(),
            forall|k: int| 1 <= k < i ==> (meaning::written_int(#[trigger] args@[k]) matches Some(n) && n >= 0),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        match written_int(&args[i]) {
            Some(n) if n >= 0 => {}
            _ => {
                proof! { assert(!(meaning::written_int(args@[i as int]) matches Some(n) && n >= 0)); }
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `string(x)`.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs)
                ==> worth(w, r, here, meaning::core(w.env, casting(Type::Str), vs)),
)]
fn as_text(terms: &[Term]) -> Term {
    let all = copies(terms);
    proof_decl! { let ghost given = all@; }
    let first = Term::call("cast", all);
    proof_decl! { let ghost before = first; }
    let made = first.with("to", "string");
    proof! {
        spelled!["string"];
        assert forall|w: World, here: Scope, vs: Seq<Value>|
            #[trigger] all_worth(w, terms@, here, vs)
            implies worth(w, made, here, meaning::core(w.env, casting(Type::Str), vs)) by {
            let g = casting(Type::Str);
            let u = meaning::core(w.env, g, vs);
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
            x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vs, u)) by {
                lemma_calls("cast"@, each(given));
                Type::Str.lemma_reads();
                lemma_cast_made(before.formal(), made.formal(), each(given), Type::Str, x);
                lemma_core(w.env, g, g, vs);
            }
            lemma_comes(w, made, given, here, vs, u);
        }
    }
    made
}

/// A value as a whole number.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, *of, here, v)
                ==> worth(w, r, here, meaning::core(w.env, casting(Type::Int), seq![v])),
)]
pub(super) fn as_whole(of: &Term) -> Term {
    let own = vec![of.again()];
    proof_decl! { let ghost given = own@; }
    let first = Term::call("cast", own);
    proof_decl! { let ghost before = first; }
    let made = first.with("to", "int");
    proof! {
        spelled!["int"];
        assert forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, *of, here, v)
            implies worth(w, made, here, meaning::core(w.env, casting(Type::Int), seq![v])) by {
            let g = casting(Type::Int);
            let vs = seq![v];
            let u = meaning::core(w.env, g, vs);
            assert(worth(w, given[0], here, vs[0]));
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
            x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vs, u)) by {
                lemma_calls("cast"@, each(given));
                Type::Int.lemma_reads();
                lemma_cast_made(before.formal(), made.formal(), each(given), Type::Int, x);
                lemma_core(w.env, g, g, vs);
            }
            lemma_comes(w, made, given, here, vs, u);
        }
    }
    made
}

/// The start of a bucket of this width.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, t: Value|
            #[trigger] worth(w, time, here, t)
                ==> worth(w, r, here, meaning::core(w.env, binned(width.0 as int), seq![t])),
)]
fn bin(time: Term, width: Duration) -> Term {
    let args = vec![time];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("bin", args);
    proof_decl! { let ghost before = first; }
    let made = first.with("width", width);
    proof! {
        assert forall|w: World, here: Scope, t: Value|
            #[trigger] worth(w, time, here, t)
            implies worth(w, made, here, meaning::core(w.env, binned(width.0 as int), seq![t])) by {
            let g = binned(width.0 as int);
            let vals = seq![t];
            let u = meaning::core(w.env, g, vals);
            assert(worth(w, given[0], here, vals[0]));
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
            x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vals, u)) by {
                lemma_calls("bin"@, each(given));
                lemma_bin_made(before.formal(), made.formal(), each(given), width, x);
                lemma_core(w.env, g, g, vals);
            }
            lemma_comes(w, made, given, here, vals, u);
        }
    }
    made
}

/// `log(x)`, to base 10, and `log(x, y)`, to a base that is written.
#[verus_spec(r =>
    requires
        terms@.len() == args@.len(),
    ensures
        forall|w: World, here: Scope, vs: Seq<Value>, t: Value, q: Asked|
            #![trigger all_worth(w, terms@, here, vs), meaning::given(q, Function::Log, args@, vs, t)]
            q.env == w.env && all_worth(w, terms@, here, vs)
                ==> match (r, meaning::given(q, Function::Log, args@, vs, t)) {
                    (Some(made), Some(v)) => worth(w, made, here, v),
                    (None, None) => true,
                    _ => false,
                },
)]
fn logarithm(args: &[Part], terms: &[Term]) -> Option<Term> {
    let base = if args.len() == 1 {
        10
    } else if args.len() == 2 {
        match written_int(&args[1]) {
            Some(base) if base > 1 => base,
            _ => return None,
        }
    } else {
        return None;
    };
    let of = vec![terms[0].again()];
    proof_decl! { let ghost given = of@; }
    let first = Term::call("log", of);
    proof_decl! { let ghost before = first; }
    let written = int(base);
    proof_decl! { let ghost said = written.formal(); }
    let made = first.with("base", written);
    proof! {
        assert forall|w: World, here: Scope, vs: Seq<Value>, t: Value, q: Asked|
            #![trigger all_worth(w, terms@, here, vs), meaning::given(q, Function::Log, args@, vs, t)]
            q.env == w.env && all_worth(w, terms@, here, vs)
            implies (meaning::given(q, Function::Log, args@, vs, t) matches Some(v) && worth(w, made, here, v)) by {
            let g = means::Function::Log { base: Some(Value::Int(base as int)) };
            let vals = seq![vs[0]];
            let u = meaning::core(w.env, g, vals);
            if args@.len() == 1 {
                assert(vs =~= vals);
            }
            assert(worth(w, terms@[0], here, vs[0]));
            assert(worth(w, given[0], here, vals[0]));
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
            x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vals, u)) by {
                lemma_calls("log"@, each(given));
                assert(said == formal::Json::Int(base as int));
                lemma_log_made(before.formal(), made.formal(), each(given), base as int, x);
                lemma_core(w.env, g, g, vals);
            }
            lemma_comes(w, made, given, here, vals, u);
        }
    }
    Some(made)
}

#[verus_verify]
impl Lower<'_, '_> {
    /// What a call gives, from its arguments and their values. `time` is what a
    /// `timebucket` reads: the first of two arguments as a time, or the event's.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), worth(w, time, here, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && worth(w, time, here, t) && terms.len() == args.len() && lasting(w, f, terms@, here, vs)
                    ==> worth(w, r, here, meaning::called(q, f, name@, args@, vs, t, at)),
    )]
    pub fn call(
        &self,
        f: Function,
        name: &str,
        args: &[Part],
        terms: Vec<Term>,
        time: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! {
            let ghost values_of = terms@;
            let ghost read_time = time;
        }
        let (why, reads) = match f {
            Function::Located => (Why::Closed, Depends::Outside),
            Function::Computed => (Why::Unsupported, Depends::Args),
            Function::Listed => (Why::Closed, Depends::Args),
            Function::Unlisted => (Why::Unresolved, Depends::Args),
            _ => {
                if let Some(test) = self.tested(f, args, &terms, at) {
                    proof_decl! { let ghost holds = test; }
                    let r = self.bool(test, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                            #![trigger self.fits(q, w, here), all_worth(w, values_of, here, vs), worth(w, read_time, here, t)]
                            self.fits(q, w, here) && all_worth(w, values_of, here, vs) && worth(w, read_time, here, t) && values_of.len() == args.len() && lasting(w, f, values_of, here, vs)
                            implies worth(w, r, here, meaning::called(q, f, name@, args@, vs, t, at)) by {
                            assert(meaning::tested(q, f, args@, vs) is Some);
                            assert(true_when(w, holds, here, meaning::tested(q, f, args@, vs)->0));
                        }
                    }
                    return r;
                }
                return match self.given(f, args, &terms, time, at) {
                    Some(made) => {
                        proof_decl! { let ghost written = made; }
                        let r = term(self.s, made, at);
                        proof! {
                            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                                #![trigger self.fits(q, w, here), all_worth(w, values_of, here, vs), worth(w, read_time, here, t)]
                                self.fits(q, w, here) && all_worth(w, values_of, here, vs) && worth(w, read_time, here, t) && values_of.len() == args.len() && lasting(w, f, values_of, here, vs)
                                implies worth(w, r, here, meaning::called(q, f, name@, args@, vs, t, at)) by {
                                assert(meaning::tested(q, f, args@, vs) is None);
                                assert(meaning::given(q, f, args@, vs, t) is Some);
                                assert(worth(w, written, here, meaning::given(q, f, args@, vs, t)->0));
                            }
                        }
                        r
                    }
                    None => {
                        let r = self.boxed(name, Why::Unsupported, at);
                        proof! {
                            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                                #![trigger self.fits(q, w, here), all_worth(w, values_of, here, vs), worth(w, read_time, here, t)]
                                self.fits(q, w, here) && all_worth(w, values_of, here, vs) && worth(w, read_time, here, t) && values_of.len() == args.len() && lasting(w, f, values_of, here, vs)
                                implies worth(w, r, here, meaning::called(q, f, name@, args@, vs, t, at)) by {
                                assert(meaning::tested(q, f, args@, vs) is None);
                                assert(meaning::given(q, f, args@, vs, t) is None);
                            }
                        }
                        r
                    }
                };
            }
        };
        self.answered(name, why, reads, terms, at)
    }

    /// Whether an address is in one of these networks.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                self.fits(q, w, here) && worth(w, of, here, v)
                    ==> true_when(w, r, here, meaning::in_one(q, v, networks@.map_values(|n: &str| n@))),
    )]
    fn in_one(&self, of: Term, networks: &[&str], at: ByteSpan) -> Predicate {
        let mut values = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= networks@.len(),
                values@.len() == i,
                forall|k: int, q: Asked, w: World, here: Scope|
                    #![trigger self.fits(q, w, here), values@[k]]
                    0 <= k < i && self.fits(q, w, here) ==> worth(w, values@[k], here, Value::Str(networks@[k]@)),
            decreases networks@.len() - i,
        ))]
        while i < networks.len() {
            values.push(self.text(networks[i], at));
            i += 1;
        }
        proof_decl! {
            let ghost listed_in = values@;
            let ghost held = of;
        }
        let test = Predicate::test(of, Op::Cidr, values, Truth::False);
        proof_decl! { let ghost made = test; }
        let r = put(self.s, test, at);
        proof! {
            let written = networks@.map_values(|n: &str| n@);
            let vals = written.map_values(|n: Text| Value::Str(n));
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, held, here, v)]
                self.fits(q, w, here) && worth(w, held, here, v) implies true_when(w, r, here, meaning::in_one(q, v, written)) by {
                assert forall|k: int| 0 <= k < listed_in.len() implies worth(w, #[trigger] listed_in[k], here, vals[k]) by {
                    assert(self.fits(q, w, here));
                }
                lemma_in_networks(w, r, made, held, listed_in, here, v, vals);
            }
        }
        r
    }

    /// `isempty(x)`: an empty text, or nothing.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                self.fits(q, w, here) && worth(w, of, here, v)
                    ==> true_when(w, r, here, meaning::passes(q, means::Op::Eq, meaning_case(), v, Value::Str(Seq::empty()))),
    )]
    fn empty(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost held = of; }
        let empty = vec![self.text("", at)];
        proof_decl! { let ghost written = empty@[0]; }
        let r = self.or_absent(of, Op::Eq(None), empty, at);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, held, here, v)]
                self.fits(q, w, here) && worth(w, held, here, v) implies true_when(w, r, here,
                    meaning::passes(q, means::Op::Eq, meaning_case(), v, Value::Str(Seq::empty()))) by {
                assert(worth(w, written, here, Value::Str(""@)));
            }
        }
        r
    }

    /// `isblank(x)`: white space only, of one of two kinds, or nothing.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                self.fits(q, w, here) && worth(w, of, here, v)
                    ==> true_when(w, r, here, meaning::passes(q, pattern_of_blank(), meaning_case(), v, Value::Str(meaning::blank(q)))),
    )]
    fn blank(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost held = of; }
        let ascii = self.text(r"^[ \t\n\r\f]*$", at);
        let unicode = self.text(
            r"^[\t-\r \u001c-\u001f\u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]*$",
            at,
        );
        proof_decl! {
            let ghost narrow = ascii;
            let ghost wide = unicode;
        }
        let pattern = vec![self.either_term("blank", ascii, unicode, at)];
        proof_decl! { let ghost written = pattern@[0]; }
        let op = Op::Regex(Choice::of(Case::Exact), Dialect::Java, "", Span::Whole);
        proof_decl! { let ghost by_op = op; }
        let r = self.or_absent(of, op, pattern, at);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert(asked(by_op) == pattern_of_blank());
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, held, here, v)]
                self.fits(q, w, here) && worth(w, held, here, v) implies true_when(w, r, here,
                    meaning::passes(q, pattern_of_blank(), meaning_case(), v, Value::Str(meaning::blank(q)))) by {
                let u = Value::Str(meaning::blank(q));
                if meaning::other(q, "blank"@) {
                    assert(worth(w, wide, here, u));
                } else {
                    assert(worth(w, narrow, here, u));
                }
                assert(worth(w, written, here, u));
            }
        }
        r
    }

    /// `x in_net y`: the networks are what the second argument has.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, of_these: Value|
                #![trigger worth(w, of, here, v), worth(w, network, here, of_these)]
                worth(w, of, here, v) && worth(w, network, here, of_these)
                    ==> true_when(w, r, here, one_meets(w.env, w.module.tokenizers, means::Op::Cidr, meaning_case(), v, listed(one(of_these)))),
    )]
    fn in_subnet(&self, of: Term, network: Term, at: ByteSpan) -> Predicate {
        let networks = vec![network];
        proof_decl! {
            let ghost held = of;
            let ghost written = networks@;
        }
        let test = Predicate::test(of, Op::Cidr, networks, Truth::False);
        proof_decl! { let ghost made = test; }
        let r = put(self.s, test, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value, of_these: Value|
                #![trigger worth(w, held, here, v), worth(w, network, here, of_these)]
                worth(w, held, here, v) && worth(w, network, here, of_these)
                implies true_when(w, r, here, one_meets(w.env, w.module.tokenizers, means::Op::Cidr, meaning_case(), v, listed(one(of_these)))) by {
                assert(written[0] == network);
                lemma_in_value(w, r, made, held, written, here, v, of_these, Op::Cidr);
            }
        }
        r
    }

    /// `contains(list, x)`: whether an element is equal, letter case as written.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, of_these: Value|
                #![trigger worth(w, of, here, v), worth(w, values, here, of_these)]
                worth(w, of, here, v) && worth(w, values, here, of_these)
                    ==> true_when(w, r, here, one_meets(w.env, w.module.tokenizers, means::Op::Eq, meaning_case(), v, listed(one(of_these)))),
    )]
    pub(super) fn among(&self, of: Term, values: Term, at: ByteSpan) -> Predicate {
        let items = vec![values];
        proof_decl! {
            let ghost held = of;
            let ghost written = items@;
        }
        let test = Predicate::test(of, Op::Eq(None), items, Truth::False);
        proof_decl! { let ghost made = test; }
        let r = put(self.s, test, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value, of_these: Value|
                #![trigger worth(w, held, here, v), worth(w, values, here, of_these)]
                worth(w, held, here, v) && worth(w, values, here, of_these)
                implies true_when(w, r, here, one_meets(w.env, w.module.tokenizers, means::Op::Eq, meaning_case(), v, listed(one(of_these)))) by {
                assert(written[0] == values);
                lemma_in_value(w, r, made, held, written, here, v, of_these, Op::Eq(None));
            }
        }
        r
    }

    /// A function that asks which networks an address is in.
    #[verus_spec(r =>
        ensures
            match networks_of(f) {
                Some(networks) => r matches Some(is) && forall|q: Asked, w: World, here: Scope, v: Value|
                    #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                    self.fits(q, w, here) && worth(w, of, here, v)
                        ==> true_when(w, is, here, meaning::in_one(q, v, networks)),
                None => r is None,
            },
    )]
    fn address(&self, f: Function, of: Term, at: ByteSpan) -> Option<Predicate> {
        Some(match f {
            Function::IsIp => {
                let networks = ["0.0.0.0/0", "::/0"];
                let r = self.in_one(of, &networks, at);
                proof! { assert(networks@.map_values(|n: &str| n@) =~= seq!["0.0.0.0/0"@, "::/0"@]); }
                r
            }
            Function::IsIpv4 => {
                let networks = ["0.0.0.0/0"];
                let r = self.in_one(of, &networks, at);
                proof! { assert(networks@.map_values(|n: &str| n@) =~= seq!["0.0.0.0/0"@]); }
                r
            }
            Function::IsIpv6 => {
                let networks = ["::/0"];
                let r = self.in_one(of, &networks, at);
                proof! { assert(networks@.map_values(|n: &str| n@) =~= seq!["::/0"@]); }
                r
            }
            Function::IsRfc1918 => {
                let networks = [
                    "10.0.0.0/8",
                    "172.16.0.0/12",
                    "192.168.0.0/16",
                    "127.0.0.0/8",
                ];
                let r = self.in_one(of, &networks, at);
                proof! {
                    assert(networks@.map_values(|n: &str| n@) =~= seq!["10.0.0.0/8"@, "172.16.0.0/12"@, "192.168.0.0/16"@, "127.0.0.0/8"@]);
                }
                r
            }
            Function::IsRfc4193 => {
                let networks = ["fc00::/7"];
                let r = self.in_one(of, &networks, at);
                proof! { assert(networks@.map_values(|n: &str| n@) =~= seq!["fc00::/7"@]); }
                r
            }
            _ => return None,
        })
    }

    /// A function that is a test.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && terms.len() == args.len()
                    ==> match (r, meaning::tested(q, f, args@, vs)) {
                        (Some(is), Some(so)) => true_when(w, is, here, so),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    pub fn tested(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Predicate> {
        let count = if matches!(f, Function::InSubnet | Function::Has) {
            2
        } else {
            1
        };
        if terms.len() != count || args.len() != count {
            return None;
        }
        let of = terms[0].again();
        proof_decl! { let ghost held = of; }
        proof! {
            assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                implies worth(w, held, here, vs[0]) by {
                assert(worth(w, terms@[0], here, vs[0]));
            }
        }
        Some(match f {
            Function::Bool => self.truthy_bool(of, at),
            Function::IsEmpty => self.empty(of, at),
            Function::IsBlank => self.blank(of, at),
            Function::IsText => self.typed_text(of, at),
            Function::InSubnet => {
                let network = terms[1].again();
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, network, here, vs[1]) by {
                        assert(worth(w, terms@[1], here, vs[1]));
                    }
                }
                self.in_subnet(of, network, at)
            }
            Function::Has => {
                let value = terms[1].again();
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, value, here, vs[1]) by {
                        assert(worth(w, terms@[1], here, vs[1]));
                    }
                }
                self.among(of, value, at)
            }
            _ => return self.address(f, of, at),
        })
    }

    /// A test that a value passes too that is not there.
    #[verus_spec(r =>
        requires
            values@.len() == 1,
            compares_exactly(op),
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, x: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v), worth(w, values@[0], here, x)]
                self.fits(q, w, here) && worth(w, of, here, v) && worth(w, values@[0], here, x) && !(x is Missing) && !(x is List)
                    ==> true_when(w, r, here, meaning::passes(q, asked(op), meaning_case(), v, x)),
    )]
    fn or_absent(&self, of: Term, op: Op, values: Vec<Term>, at: ByteSpan) -> Predicate {
        proof_decl! {
            let ghost held = of;
            let ghost written = values@;
            let ghost by_op = op;
        }
        let test = Predicate::test(of, op, values, Truth::True);
        proof_decl! { let ghost made = test; }
        let r = put(self.s, test, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, x: Value|
                #![trigger self.fits(q, w, here), worth(w, held, here, v), worth(w, written[0], here, x)]
                self.fits(q, w, here) && worth(w, held, here, v) && worth(w, written[0], here, x) && !(x is Missing) && !(x is List)
                implies true_when(w, r, here, meaning::passes(q, asked(by_op), meaning_case(), v, x)) by {
                let vals = seq![x];
                lemma_compared(vals);
                let so = meaning::passes(q, asked(by_op), meaning_case(), v, x);
                assert forall|t: means::Test| #[trigger] read_as(t, by_op, Truth::True)
                    implies (tests_as(w.env, w.module.tokenizers, t, v, vals) is True) == so by {
                    lemma_passed(w.env, w.module.tokenizers, t, v, x);
                    lemma_asked(by_op, t);
                    lemma_same_compare(w.env, w.module.tokenizers, t, asked(by_op), meaning_case());
                }
                lemma_test_value(w, r, made, held, by_op, written, Truth::True, here, v, vals, so);
            }
        }
        r
    }

    /// A call of two values, at its place.
    #[verus_spec(r =>
        requires
            function@ == "least"@ || function@ == "greatest"@,
        ensures
            forall|w: World, here: Scope, u: Value, v: Value|
                #![trigger worth(w, *a, here, u), worth(w, *b, here, v)]
                worth(w, *a, here, u) && worth(w, *b, here, v)
                    ==> worth(w, r, here, meaning::core(w.env, named(function@)->0, seq![u, v])),
    )]
    fn of_two(&self, function: &str, a: &Term, b: &Term, at: ByteSpan) -> Term {
        let args = vec![a.again(), b.again()];
        proof_decl! { let ghost given = args@; }
        let call = Term::call(function, args);
        proof_decl! { let ghost made = call; }
        let r = term(self.s, call, at);
        proof! {
            spelled!["least" "greatest"];
            assert forall|w: World, here: Scope, u: Value, v: Value|
                #![trigger worth(w, *a, here, u), worth(w, *b, here, v)]
                worth(w, *a, here, u) && worth(w, *b, here, v)
                implies worth(w, r, here, meaning::core(w.env, named(function@)->0, seq![u, v])) by {
                let f = named(function@)->0;
                let vals = seq![u, v];
                let gives_of = meaning::core(w.env, f, vals);
                assert(worth(w, given[0], here, vals[0]));
                assert(worth(w, given[1], here, vals[1]));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && terms_say(each(given), xs) && comes(w.env, g, vals, gives_of)) by {
                    assert(says_term(made.formal(), x));
                    lemma_named(function@, each(given), x->Call_0);
                    lemma_core(w.env, f, f, vals);
                }
                lemma_comes(w, r, given, here, vals, gives_of);
            }
        }
        r
    }

    /// `min(a, b)`, `max(a, b)`: what they give when one is null is open.
    #[verus_spec(r =>
        requires
            function@ == "least"@ || function@ == "greatest"@,
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *a, here, u), worth(w, *b, here, v)]
                self.fits(q, w, here) && worth(w, *a, here, u) && worth(w, *b, here, v)
                    ==> worth(w, r, here, meaning::extreme(q, named(function@)->0, seq![u, v])),
    )]
    fn extreme(&self, function: &str, a: &Term, b: &Term, at: ByteSpan) -> Term {
        let (first, second_of) = (a.again(), b.again());
        proof_decl! {
            let ghost one_term = first;
            let ghost other_term = second_of;
        }
        let there = both(
            self.s,
            present(self.s, first, at),
            present(self.s, second_of, at),
            at,
        );
        let then = self.of_two(function, a, b, at);
        proof_decl! {
            let ghost when = there;
            let ghost taken_then = then;
        }
        let chosen = Term::choose(vec![(there, then)], None);
        proof_decl! { let ghost picked = chosen; }
        let strict = term(self.s, chosen, at);
        let made = self.of_two(function, a, b, at);
        proof_decl! {
            let ghost left = made;
            let ghost right = strict;
        }
        let r = self.either_term("least-missing", made, strict, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *a, here, u), worth(w, *b, here, v)]
                self.fits(q, w, here) && worth(w, *a, here, u) && worth(w, *b, here, v)
                implies worth(w, r, here, meaning::extreme(q, named(function@)->0, seq![u, v])) by {
                let gives_of = meaning::core(w.env, named(function@)->0, seq![u, v]);
                assert(worth(w, left, here, gives_of));
                let so = crate::told::there(u) && crate::told::there(v);
                assert(worth(w, one_term, here, u));
                assert(worth(w, other_term, here, v));
                assert(true_when(w, when, here, so));
                lemma_only_case(w, picked, when, taken_then, here, so, gives_of);
                assert(worth(w, right, here, if so { gives_of } else { Value::Missing }));
            }
        }
        r
    }

    /// `string(x)`: what it gives of a null is open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> worth(w, r, here, meaning::printed(q, meaning::core(w.env, casting(Type::Str), vs))),
    )]
    fn printed(&self, terms: &[Term], at: ByteSpan) -> Term {
        let value = as_text(terms);
        let worded = self.or_word(as_text(terms), "null", at);
        self.either_term("text-of-null", value, worded, at)
    }

    /// `trim`, of white space or of these characters.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, s: TextSide|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), side_word(s)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && side@ == side_word(s)
                    ==> match (r, meaning::trimmed(q, s, args@, vs)) {
                        (Some(made), Some(v)) => worth(w, made, here, v),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    fn trimmed(&self, side: &str, args: &[Part], terms: &[Term]) -> Option<Term> {
        let chars = if args.len() == 1 {
            None
        } else if args.len() == 2 {
            let chars = written_text(&args[1])?;
            // A module names no empty set of characters.
            if chars.is_empty() {
                return None;
            }
            Some(chars)
        } else {
            return None;
        };
        let of = vec![terms[0].again()];
        proof_decl! { let ghost given = of@; }
        let sided = Term::call("trim", of).with("side", side);
        proof_decl! { let ghost before = sided; }
        let made = match chars {
            Some(chars) => sided.with("chars", chars),
            None => sided,
        };
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, s: TextSide|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), side_word(s)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && side@ == side_word(s)
                implies (meaning::trimmed(q, s, args@, vs) matches Some(v) && worth(w, made, here, v)) by {
                let named_chars = match chars {
                    Some(chars) => Some(chars@),
                    None => None,
                };
                let f = means::Function::Trim { chars: named_chars, side: means::Choice::Set(s) };
                let vals = seq![vs[0]];
                let u = meaning::core(w.env, f, vals);
                assert(worth(w, terms@[0], here, vs[0]));
                assert(worth(w, given[0], here, vals[0]));
                assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && terms_say(each(given), xs) && comes(w.env, g, vals, u)) by {
                    let said = match named_chars {
                        Some(c) => Some(formal::Json::Str(c)),
                        None => None,
                    };
                    lemma_trim_made(before.formal(), made.formal(), each(given), s, said, named_chars, x);
                    lemma_core(w.env, f, f, vals);
                }
                lemma_comes(w, made, given, here, vals, u);
            }
        }
        Some(made)
    }

    /// `len` and `substr`, which count characters in a way that is open.
    #[verus_spec(r =>
        requires
            name@ == "length"@ || name@ == "substring"@,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> worth(w, r, here, meaning::core(w.env, counting(name@, meaning::unit(q)), vs)),
    )]
    fn counted(&self, name: &str, terms: &[Term]) -> Term {
        let why = self.unknown("length-unit");
        let unit = Choice::open(&why, "utf16", "char");
        let all = copies(terms);
        proof_decl! { let ghost given = all@; }
        let first = Term::call(name, all);
        proof_decl! { let ghost before = first; }
        let made = first.with("unit", unit);
        proof! {
            spelled!["utf16" "char"];
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies worth(w, made, here, meaning::core(w.env, counting(name@, meaning::unit(q)), vs)) by {
                let g = counting(name@, meaning::unit(q));
                assert(why.name() == open_name(q, "length-unit"@));
                assert(unit_taken(w.env, why.name()) == meaning::unit(q));
                let u = meaning::core(w.env, g, vs);
                assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vs, u)) by {
                    lemma_calls(name@, each(given));
                    lemma_unit_made(before.formal(), made.formal(), name@, each(given), why, x);
                    assert(same(w.env, x->Call_0, counting(name@, unit_taken(w.env, why.name()))));
                    lemma_core(w.env, x->Call_0, g, vs);
                }
                lemma_comes(w, made, given, here, vs, u);
            }
        }
        made
    }

    /// `lower` and `upper`, whose case mapping is open.
    #[verus_spec(r =>
        requires
            name@ == "lower"@ || name@ == "upper"@,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> worth(w, r, here, meaning::core(w.env, mapping_by(name@, meaning::mapping(q)), vs)),
    )]
    fn mapped(&self, name: &str, terms: &[Term]) -> Term {
        let why = self.unknown("case-mapping");
        let case = Choice::open(&why, Case::Simple, Case::Full);
        let all = copies(terms);
        proof_decl! { let ghost given = all@; }
        let first = Term::call(name, all);
        proof_decl! { let ghost before = first; }
        let made = first.with("case", case);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies worth(w, made, here, meaning::core(w.env, mapping_by(name@, meaning::mapping(q)), vs)) by {
                let g = mapping_by(name@, meaning::mapping(q));
                assert(why.name() == open_name(q, "case-mapping"@));
                assert(case_taken(w.env, why.name()) == meaning::mapping(q));
                let u = meaning::core(w.env, g, vs);
                assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vs, u)) by {
                    lemma_calls(name@, each(given));
                    lemma_mapping_made(before.formal(), made.formal(), name@, each(given), why, x);
                    assert(same(w.env, x->Call_0, mapping_by(name@, case_taken(w.env, why.name()))));
                    lemma_core(w.env, x->Call_0, g, vs);
                }
                lemma_comes(w, made, given, here, vs, u);
            }
        }
        made
    }

    /// `replace`: of an RE2 pattern, ignoring letter case.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *of, here, v)]
                self.fits(q, w, here) && worth(w, *of, here, v)
                    ==> worth(w, r, here, meaning::core(
                        w.env,
                        replacing(meaning::case_of(q, false)),
                        seq![v, Value::Str(pattern@), Value::Str(new@)],
                    )),
    )]
    fn replaced(&self, of: &Term, pattern: &str, new: &str, at: ByteSpan) -> Term {
        let args = vec![of.again(), self.text(pattern, at), self.text(new, at)];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("replace", args);
        proof_decl! { let ghost called = first; }
        let dialect = first.with("dialect", "re2");
        proof_decl! { let ghost after_dialect = dialect; }
        let folding = self.folding(false);
        proof_decl! { let ghost case = folding.formal(); }
        let cased = dialect.with("case", folding);
        proof_decl! { let ghost after_case = cased; }
        let made = cased.with("first", false);
        proof! {
            spelled!["re2"];
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *of, here, v)]
                self.fits(q, w, here) && worth(w, *of, here, v)
                implies worth(w, made, here, meaning::core(
                    w.env,
                    replacing(meaning::case_of(q, false)),
                    seq![v, Value::Str(pattern@), Value::Str(new@)],
                )) by {
                let g = replacing(meaning::case_of(q, false));
                let vals = seq![v, Value::Str(pattern@), Value::Str(new@)];
                let u = meaning::core(w.env, g, vals);
                assert(worth(w, given[0], here, vals[0]));
                assert(worth(w, given[1], here, vals[1]));
                assert(worth(w, given[2], here, vals[2]));
                assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vals, u)) by {
                    lemma_calls("replace"@, each(given));
                    lemma_replace_made(called.formal(), after_dialect.formal(), after_case.formal(), made.formal(), each(given), case, x);
                    let c = form::option::<Case>(case)->0;
                    assert(taken(w.env, c) == meaning::case_of(q, false));
                    lemma_core(w.env, x->Call_0, g, vals);
                }
                lemma_comes(w, made, given, here, vals, u);
            }
        }
        made
    }

    /// `number(x)`: NaN of a text that is none, and 0 of null.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *of, here, v)]
                self.fits(q, w, here) && worth(w, *of, here, v)
                    ==> worth(w, r, here, if there(v) {
                        meaning::or_nan(meaning::core(w.env, casting(Type::Real), seq![v]))
                    } else {
                        Value::Int(0)
                    }),
    )]
    fn as_number(&self, of: &Term, at: ByteSpan) -> Term {
        let own = of.again();
        proof_decl! { let ghost held = own; }
        let of_shared = self.share(own, "$value", at);
        proof_decl! { let ghost shared = of_shared; }
        let first_read = of_shared.read.again();
        proof_decl! { let ghost first_term = first_read; }
        let there_is = present(self.s, first_read, at);
        let args = vec![of_shared.read.again()];
        proof_decl! {
            let ghost when = there_is;
            let ghost given = args@;
        }
        let call = Term::call("cast", args);
        proof_decl! { let ghost before = call; }
        let cast = call.with("to", "real");
        proof_decl! { let ghost made_cast = cast; }
        let placed = term(self.s, cast, at);
        proof_decl! { let ghost read = placed; }
        let read_or_nan = self.or_nan(placed, at);
        proof_decl! { let ghost or_not = read_or_nan; }
        let zero = self.constant(Constant::Int(0), at);
        proof_decl! { let ghost none = zero; }
        let chosen = self.choose(there_is, read_or_nan, zero, at);
        proof_decl! { let ghost picked = chosen; }
        let r = self.unshare(of_shared, chosen, at);
        proof! {
            spelled!["real"];
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *of, here, v)]
                self.fits(q, w, here) && worth(w, *of, here, v)
                implies worth(w, r, here, if there(v) {
                    meaning::or_nan(meaning::core(w.env, casting(Type::Real), seq![v]))
                } else {
                    Value::Int(0)
                }) by {
                let g = casting(Type::Real);
                let vals = seq![v];
                let u = meaning::core(w.env, g, vals);
                let within = inner(shared, here, v);
                assert(worth(w, held, here, v));
                assert(worth(w, shared.whole(), here, v) && worth(w, shared.read, within, v));
                assert(worth(w, first_term, within, v));
                assert(worth(w, given[0], within, vals[0]));
                assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(w.env, f, vals, u)) by {
                    assert(says_term(made_cast.formal(), x));
                    lemma_calls("cast"@, each(given));
                    Type::Real.lemma_reads();
                    lemma_cast_made(before.formal(), made_cast.formal(), each(given), Type::Real, x);
                    lemma_core(w.env, g, g, vals);
                }
                lemma_comes(w, read, given, within, vals, u);
                assert(true_when(w, when, within, there(v)));
                assert(worth(w, or_not, within, meaning::or_nan(u)));
                reveal_strlit("$value");
                assert(self.fits(q, w, within));
                assert(worth(w, none, within, Value::Int(0)));
                assert(worth(w, picked, within, if there(v) { meaning::or_nan(u) } else { Value::Int(0) }));
            }
        }
        r
    }

    /// A function of a value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), worth(w, time, here, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && worth(w, time, here, t) && terms.len() == args.len() && lasting(w, f, terms@, here, vs)
                    ==> match (r, meaning::given(q, f, args@, vs, t)) {
                        (Some(made), Some(v)) => worth(w, made, here, v),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    fn given(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        time: Term,
        at: ByteSpan,
    ) -> Option<Term> {
        if terms.len() != args.len() {
            return None;
        }
        proof! {
            spelled!["length" "lower" "upper"];
        }
        match f {
            Function::Abs
            | Function::Ceiling
            | Function::Floor
            | Function::Sqrt
            | Function::Exp
            | Function::Ln
            | Function::Pow
            | Function::Log => self.of_numbers(f, args, terms, at),
            Function::Min if args.len() == 2 => self.of_numbers(f, args, terms, at),
            Function::Max if args.len() == 2 => self.of_numbers(f, args, terms, at),
            Function::Len if args.len() == 1 => Some(self.counted("length", terms)),
            Function::Lower if args.len() == 1 => Some(self.mapped("lower", terms)),
            Function::Upper if args.len() == 1 => Some(self.mapped("upper", terms)),
            Function::Trim
            | Function::TrimStart
            | Function::TrimEnd
            | Function::Substr
            | Function::Replace
            | Function::Text
            | Function::Number => self.of_text(f, args, terms, at),
            Function::Bucket => {
                let first = if args.is_empty() {
                    None
                } else {
                    kind_of(&args[0])
                };
                let width = bucketed(args, first)?;
                Some(bin(time, width))
            }
            _ => self.of_array(f, args, terms, at),
        }
    }

    /// A function that counts with its values, or takes the least or the greatest of two.
    #[verus_spec(r =>
        requires
            terms.len() == args.len(),
            f is Abs || f is Ceiling || f is Floor || f is Sqrt || f is Exp || f is Ln || f is Pow || f is Log
                || ((f is Min || f is Max) && args.len() == 2),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), meaning::given(q, f, args@, vs, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> match (r, meaning::given(q, f, args@, vs, t)) {
                        (Some(made), Some(v)) => worth(w, made, here, v),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    fn of_numbers(&self, f: Function, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        proof! {
            spelled!["abs" "ceil" "floor" "sqrt" "exp" "log" "pow" "least" "greatest"];
        }
        match f {
            Function::Abs => of_count("abs", 1, args, terms),
            Function::Ceiling => of_count("ceil", 1, args, terms),
            Function::Floor => of_count("floor", 1, args, terms),
            Function::Sqrt => of_count("sqrt", 1, args, terms),
            Function::Exp => of_count("exp", 1, args, terms),
            Function::Ln => of_count("log", 1, args, terms),
            Function::Pow => of_count("pow", 2, args, terms),
            Function::Log => logarithm(args, terms),
            Function::Min => {
                let r = self.extreme("least", &terms[0], &terms[1], at);
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, terms@[0], here, vs[0]) && worth(w, terms@[1], here, vs[1]) && vs =~= seq![vs[0], vs[1]] by {
                        assert(worth(w, terms@[0], here, vs[0]));
                        assert(worth(w, terms@[1], here, vs[1]));
                    }
                }
                Some(r)
            }
            Function::Max => {
                let r = self.extreme("greatest", &terms[0], &terms[1], at);
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, terms@[0], here, vs[0]) && worth(w, terms@[1], here, vs[1]) && vs =~= seq![vs[0], vs[1]] by {
                        assert(worth(w, terms@[0], here, vs[0]));
                        assert(worth(w, terms@[1], here, vs[1]));
                    }
                }
                Some(r)
            }
            _ => None,
        }
    }

    /// A function that reads a text, or a value as the text or the number it is.
    #[verus_spec(r =>
        requires
            terms.len() == args.len(),
            f is Trim || f is TrimStart || f is TrimEnd || f is Substr || f is Replace || f is Text || f is Number,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), meaning::given(q, f, args@, vs, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> match (r, meaning::given(q, f, args@, vs, t)) {
                        (Some(made), Some(v)) => worth(w, made, here, v),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    fn of_text(&self, f: Function, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        proof! {
            spelled!["substring" "both" "start" "end"];
            assert(side_word(TextSide::Both) == "both"@ && side_word(TextSide::Start) == "start"@
                && side_word(TextSide::End) == "end"@);
        }
        match f {
            Function::Trim => self.trimmed("both", args, terms),
            Function::TrimStart => self.trimmed("start", args, terms),
            Function::TrimEnd => self.trimmed("end", args, terms),
            Function::Substr if args.len() == 2 || args.len() == 3 => {
                if !bounds_written(args) {
                    return None;
                }
                Some(self.counted("substring", terms))
            }
            Function::Replace if args.len() == 3 => {
                let (pattern, new) = (written_text(&args[1])?, written_text(&args[2])?);
                let new = replacement(new)?;
                if pattern.is_empty() {
                    return None;
                }
                let r = self.replaced(&terms[0], pattern, &new, at);
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, terms@[0], here, vs[0]) by {
                        assert(worth(w, terms@[0], here, vs[0]));
                    }
                }
                Some(r)
            }
            Function::Text if args.len() == 1 => Some(self.printed(terms, at)),
            Function::Number if args.len() == 1 => {
                let r = self.as_number(&terms[0], at);
                proof! {
                    assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, terms@, here, vs)
                        implies worth(w, terms@[0], here, vs[0]) && vs =~= seq![vs[0]] by {
                        assert(worth(w, terms@[0], here, vs[0]));
                    }
                }
                Some(r)
            }
            _ => None,
        }
    }
}

verus! {

/// What is written so far, with what follows.
spec fn after(done: Text, rest: Option<Text>) -> Option<Text> {
    match rest {
        Some(rest) => Some(done + rest),
        None => None,
    }
}

/// What is written stands before what follows, however it is split.
proof fn lemma_after(done: Text, next: Text, rest: Option<Text>)
    ensures
        after(done + next, rest) == after(done, after(next, rest)),
{
    if let Some(rest) = rest {
        assert((done + next) + rest =~= done + (next + rest));
    }
}

/// The networks that a function asks an address of. `None` for another function.
spec fn networks_of(f: Function) -> Option<Seq<Text>> {
    match f {
        Function::IsIp => Some(seq!["0.0.0.0/0"@, "::/0"@]),
        Function::IsIpv4 => Some(seq!["0.0.0.0/0"@]),
        Function::IsIpv6 => Some(seq!["::/0"@]),
        Function::IsRfc1918 => Some(
            seq!["10.0.0.0/8"@, "172.16.0.0/12"@, "192.168.0.0/16"@, "127.0.0.0/8"@],
        ),
        Function::IsRfc4193 => Some(seq!["fc00::/7"@]),
        _ => None,
    }
}

/// Letter case as it is written.
pub(super) open spec fn meaning_case() -> Case {
    Case::Exact
}

/// The operator of a pattern of Java that the whole text is read by.
spec fn pattern_of_blank() -> means::Op {
    means::Op::Regex(
        means::Choice::Set(Dialect::Java),
        Seq::empty(),
        means::Choice::Set(Span::Whole),
    )
}

/// The function that a call with no option is read as.
pub(super) open spec fn named(name: Text) -> Option<means::Function> {
    if name == "abs"@ {
        Some(means::Function::Abs)
    } else if name == "ceil"@ {
        Some(means::Function::Ceil)
    } else if name == "floor"@ {
        Some(means::Function::Floor)
    } else if name == "sqrt"@ {
        Some(means::Function::Sqrt)
    } else if name == "exp"@ {
        Some(means::Function::Exp)
    } else if name == "log"@ {
        Some(means::Function::Log { base: None })
    } else if name == "pow"@ {
        Some(means::Function::Pow)
    } else if name == "least"@ {
        Some(means::Function::Least)
    } else if name == "greatest"@ {
        Some(means::Function::Greatest)
    } else if name == "subtract"@ {
        Some(means::Function::Subtract)
    } else if name == "multiply"@ {
        Some(means::Function::Multiply)
    } else if name == "list"@ {
        Some(means::Function::List)
    } else if name == "size"@ {
        Some(means::Function::Size)
    } else if name == "list_distinct"@ {
        Some(means::Function::ListDistinct)
    } else if name == "list_sort"@ {
        Some(means::Function::ListSort)
    } else if name == "list_sum"@ {
        Some(means::Function::ListSum)
    } else if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "get"@ {
        Some(means::Function::Get)
    } else if name == "to_json"@ {
        Some(means::Function::ToJson)
    } else if name == "parse_json"@ {
        Some(means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) })
    } else if name == "join"@ {
        Some(means::Function::Join)
    } else if name == "split"@ {
        Some(means::Function::Split)
    } else if name == "slice"@ {
        Some(means::Function::Slice)
    } else {
        None
    }
}

/// The function that counts characters.
spec fn counting(name: Text, unit: TextUnit) -> means::Function {
    if name == "length"@ {
        means::Function::Length { unit: means::Choice::Set(unit) }
    } else {
        means::Function::Substring { unit: means::Choice::Set(unit) }
    }
}

/// The function that changes the case of letters.
spec fn mapping_by(name: Text, case: Case) -> means::Function {
    if name == "lower"@ {
        means::Function::Lower { case: means::Choice::Set(case) }
    } else {
        means::Function::Upper { case: means::Choice::Set(case) }
    }
}

/// The `replace` of an RE2 pattern, with this letter case.
spec fn replacing(case: Case) -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
        case: means::Choice::Set(case),
        first: means::Choice::Set(false),
    }
}

/// The cast that gives nothing for what does not convert.
pub(super) open spec fn casting(to: Type) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// The start of a bucket of this width.
spec fn binned(width: int) -> means::Function {
    means::Function::Bin { width: means::Choice::Set(Value::Duration(width)), origin: None }
}

/// The word of an end of a text.
spec fn side_word(side: TextSide) -> Text {
    match side {
        TextSide::Both => "both"@,
        TextSide::Start => "start"@,
        TextSide::End => "end"@,
    }
}

/// Whether a function has no part of its own, and stops no run.
pub(super) open spec fn closed_off(f: means::Function) -> bool {
    match f {
        means::Function::Abs
        | means::Function::Ceil
        | means::Function::Floor
        | means::Function::Sqrt
        | means::Function::Exp
        | means::Function::Log { .. }
        | means::Function::Pow
        | means::Function::Least
        | means::Function::Greatest
        | means::Function::Length { .. }
        | means::Function::Lower { .. }
        | means::Function::Upper { .. }
        | means::Function::Trim { .. }
        | means::Function::Substring { .. }
        | means::Function::Replace { .. }
        | means::Function::Subtract
        | means::Function::Multiply
        | means::Function::Divide { .. }
        | means::Function::List
        | means::Function::Size
        | means::Function::ListDistinct
        | means::Function::ListSort
        | means::Function::ListSum
        | means::Function::ListConcat
        | means::Function::Get
        | means::Function::ToJson
        | means::Function::Join
        | means::Function::Split
        | means::Function::Slice => true,
        means::Function::ParseJson { on_fail } => on_fail == means::Choice::Set(OnFail::Missing),
        means::Function::Cast { on_fail, .. } => on_fail == means::Choice::Set(OnFail::Missing),
        means::Function::Bin { origin, .. } => origin is None,
        _ => false,
    }
}

/// Whether two functions do the same here: they differ in how an option is open, and the
/// environment takes the same.
pub(super) open spec fn same(e: Env, f: means::Function, g: means::Function) -> bool {
    match (f, g) {
        (means::Function::Length { unit: a }, means::Function::Length { unit: b }) => taken(e, a)
            == taken(e, b),
        (means::Function::Substring { unit: a }, means::Function::Substring { unit: b }) => taken(
            e,
            a,
        ) == taken(e, b),
        (means::Function::Lower { case: a }, means::Function::Lower { case: b }) => taken(e, a)
            == taken(e, b),
        (means::Function::Upper { case: a }, means::Function::Upper { case: b }) => taken(e, a)
            == taken(e, b),
        (
            means::Function::Replace { dialect: d, case: a, first: x },
            means::Function::Replace { dialect: c, case: b, first: y },
        ) => d == c && x == y && taken(e, a) == taken(e, b),
        _ => f == g,
    }
}

/// Whether a function gives this for these, whatever a part of its own gives.
pub(super) open spec fn comes(e: Env, f: means::Function, values: Seq<Value>, v: Value) -> bool {
    forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        runs(e, f, values, false, inner) == Ok::<Value, Stop>(v)
}

/// Two functions that do the same here give the same, whatever a part of theirs gives.
proof fn lemma_core_same(
    e: Env,
    f: means::Function,
    g: means::Function,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        same(e, f, g),
    ensures
        runs(e, f, values, false, inner) == runs(e, g, values, false, inner),
{
    reveal(runs);
    reveal(own_value);
}

/// A function with no part of its own gives the same whatever a part of its own gives.
proof fn lemma_core_closed(
    e: Env,
    g: means::Function,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        closed_off(g),
    ensures
        runs(e, g, values, false, inner) == runs(
            e,
            g,
            values,
            false,
            |i: int, v: Value| Fate::<Value>::Ok(Value::Missing),
        ),
{
    reveal(runs);
    reveal(own_value);
}

/// A function with no part of its own stops no run.
#[verifier::spinoff_prover]
proof fn lemma_core_ok(e: Env, g: means::Function, values: Seq<Value>)
    requires
        closed_off(g),
    ensures
        runs(e, g, values, false, |i: int, v: Value| Fate::<Value>::Ok(Value::Missing)) is Ok,
{
    reveal(runs);
    reveal(own_value);
}

/// A function with no part of its own gives what `core` says of one that does the same.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_core(e: Env, f: means::Function, g: means::Function, values: Seq<Value>)
    requires
        closed_off(g),
        same(e, f, g),
    ensures
        comes(e, f, values, meaning::core(e, g, values)),
{
    let none = |i: int, v: Value| Fate::<Value>::Ok(Value::Missing);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        runs(e, f, values, false, inner) == Ok::<Value, Stop>(meaning::core(e, g, values)) by {
        lemma_core_same(e, f, g, values, inner);
        lemma_core_closed(e, g, values, inner);
        lemma_core_ok(e, g, values);
        assert(runs(e, g, values, false, none) is Ok);
    }
}

/// A call of terms with values is worth what its function gives.
pub(super) proof fn lemma_comes(
    w: World,
    r: Term,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
    v: Value,
)
    requires
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && comes(w.env, f, values, v)),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_arguments_give(w, args, x->Call_1, at, values);
        lemma_call_gives(w, x->Call_0, x->Call_1, at, values, v);
    }
}

/// The names of the calls with no option, which are all different.
pub(super) proof fn lemma_names()
    ensures
        named("abs"@) == Some(means::Function::Abs),
        named("least"@) == Some(means::Function::Least),
        named("greatest"@) == Some(means::Function::Greatest),
        named("subtract"@) == Some(means::Function::Subtract),
        named("multiply"@) == Some(means::Function::Multiply),
        named("list"@) == Some(means::Function::List),
        named("size"@) == Some(means::Function::Size),
        named("list_distinct"@) == Some(means::Function::ListDistinct),
        named("list_sort"@) == Some(means::Function::ListSort),
        named("list_sum"@) == Some(means::Function::ListSum),
        named("list_concat"@) == Some(means::Function::ListConcat),
        named("get"@) == Some(means::Function::Get),
        named("to_json"@) == Some(means::Function::ToJson),
        named("parse_json"@) == Some(
            means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) },
        ),
        named("join"@) == Some(means::Function::Join),
        named("split"@) == Some(means::Function::Split),
        named("slice"@) == Some(means::Function::Slice),
{
    spelled!["abs" "floor" "ceil" "sqrt" "exp" "log" "pow" "least" "greatest" "subtract" "multiply" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "get" "to_json" "parse_json" "join" "split" "slice"];
    assert("list"@.len() == 4 && "size"@[0] == 's' && "sqrt"@[0] == 's' && "join"@[0] == 'j');
    assert("list_sort"@[5] != "list_sum"@[6] || "list_sort"@.len() != "list_sum"@.len());
}

/// A call with no option is read as the function of its name.
pub(super) proof fn lemma_named(name: Text, args: formal::Json, f: means::Function)
    requires
        named(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == named(name),
{
    lemma_names();
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "base" "exp" "coalesce" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "get" "to_json" "parse_json" "slice"];
    lemma_calls(name, args);
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::log_form);
    reveal(form::parse_json_form);
}

/// `length` and `substring` with their unit.
proof fn lemma_unit_made(
    first: formal::Json,
    r: formal::Json,
    name: Text,
    args: formal::Json,
    why: crate::form::Unknown,
    x: means::Term,
)
    requires
        name == "length"@ || name == "substring"@,
        first == call_json(name, args),
        put_in(
            first,
            "unit"@,
            open_json(
                why,
                formal::Json::List(seq![formal::Json::Str("utf16"@), formal::Json::Str("char"@)]),
            ),
            r,
        ),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && forall|e: Env|
         #[trigger]
            same(e, f, counting(name, unit_taken(e, why.name()))),
{
    spelled!["lower" "upper" "length" "substring" "unit" "utf16" "char" "call" "args" "lists" "field" "const"];
    let option = open_json(
        why,
        formal::Json::List(seq![formal::Json::Str("utf16"@), formal::Json::Str("char"@)]),
    );
    lemma_calls(name, args);
    lemma_option(first, name, args, "unit"@, option, r);
    let deep = lemma_called(r, name, args, x);
    reveal(form::function_form);
    reveal(form::length_form);
    reveal(form::substring_form);
    let c = form::option::<TextUnit>(option)->0;
    assert(form::option::<TextUnit>(option) == Some(c));
    lemma_open_option::<TextUnit>(why, TextUnit::Utf16, TextUnit::Char, c);
}

/// `lower` and `upper` with their case mapping.
proof fn lemma_mapping_made(
    first: formal::Json,
    r: formal::Json,
    name: Text,
    args: formal::Json,
    why: crate::form::Unknown,
    x: means::Term,
)
    requires
        name == "lower"@ || name == "upper"@,
        first == call_json(name, args),
        put_in(
            first,
            "case"@,
            open_json(why, formal::Json::List(seq![Case::Simple.formal(), Case::Full.formal()])),
            r,
        ),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && forall|e: Env|
         #[trigger]
            same(e, f, mapping_by(name, case_taken(e, why.name()))),
{
    spelled!["lower" "upper" "case" "simple" "full" "call" "args" "lists" "field" "const"];
    let option = open_json(
        why,
        formal::Json::List(seq![Case::Simple.formal(), Case::Full.formal()]),
    );
    lemma_calls(name, args);
    lemma_option(first, name, args, "case"@, option, r);
    let deep = lemma_called(r, name, args, x);
    reveal(form::function_form);
    reveal(form::lower_form);
    reveal(form::upper_form);
    let c = form::option::<Case>(option)->0;
    assert(form::option::<Case>(option) == Some(c));
    lemma_open_option::<Case>(why, Case::Simple, Case::Full, c);
}

/// `replace` of an RE2 pattern.
proof fn lemma_replace_made(
    first: formal::Json,
    with_dialect: formal::Json,
    with_case: formal::Json,
    r: formal::Json,
    args: formal::Json,
    case: formal::Json,
    x: means::Term,
)
    requires
        first == call_json("replace"@, args),
        put_in(first, "dialect"@, formal::Json::Str("re2"@), with_dialect),
        put_in(with_dialect, "case"@, case, with_case),
        put_in(with_case, "first"@, formal::Json::Bool(false), r),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && form::option::<Case>(
            case,
        ) is Some && f == (means::Function::Replace {
            dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
            case: form::option::<Case>(case)->0,
            first: means::Choice::Set(false),
        }),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "flags" "case" "first" "re2" "call" "args" "lists" "field" "const"];
    lemma_calls("replace"@, args);
    lemma_option(first, "replace"@, args, "dialect"@, formal::Json::Str("re2"@), with_dialect);
    lemma_option(with_dialect, "replace"@, args, "case"@, case, with_case);
    lemma_option(with_case, "replace"@, args, "first"@, formal::Json::Bool(false), r);
    let deep = lemma_called(r, "replace"@, args, x);
    reveal(form::function_form);
    reveal(form::replace_form);
    Dialect::Re2.lemma_reads();
    lemma_word(false, formal::Json::Bool(false));
    assert(get(r, "flags"@) is None);
}

/// A cast to a type.
proof fn lemma_cast_made(
    first: formal::Json,
    r: formal::Json,
    args: formal::Json,
    to: Type,
    x: means::Term,
)
    requires
        first == call_json("cast"@, args),
        put_in(first, "to"@, to.formal(), r),
        form::option::<Type>(to.formal()) == Some(means::Choice::Set(to)),
        to.formal() is Str,
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == casting(to),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "to" "on_fail" "unit" "fraction" "open" "call" "args" "lists" "field" "const"];
    lemma_calls("cast"@, args);
    lemma_option(first, "cast"@, args, "to"@, to.formal(), r);
    let deep = lemma_called(r, "cast"@, args, x);
    reveal(form::function_form);
    reveal(form::cast_form);
}

/// `trim` of an end, or of both, with its characters where they are written.
proof fn lemma_trim_made(
    first: formal::Json,
    r: formal::Json,
    args: formal::Json,
    side: TextSide,
    said: Option<formal::Json>,
    chars: Option<Text>,
    x: means::Term,
)
    requires
        exists|called: formal::Json|
            called == call_json("trim"@, args) && put_in(
                called,
                "side"@,
                formal::Json::Str(side_word(side)),
                first,
            ),
        match chars {
            Some(chars) => chars.len() > 0 && put_in(first, "chars"@, formal::Json::Str(chars), r),
            None => r == first,
        },
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == (
        means::Function::Trim { chars, side: means::Choice::Set(side) }),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "side" "chars" "both" "start" "end" "call" "args" "lists" "field" "const" "open"];
    lemma_calls("trim"@, args);
    let word = formal::Json::Str(side_word(side));
    lemma_option(call_json("trim"@, args), "trim"@, args, "side"@, word, first);
    if let Some(chars) = chars {
        lemma_option(first, "trim"@, args, "chars"@, formal::Json::Str(chars), r);
    }
    let deep = lemma_called(r, "trim"@, args, x);
    reveal(form::function_form);
    reveal(form::trim_form);
    assert forall|u: TextSide| #[trigger] u.word() == side.word() implies u == side by {
        assert("both"@.len() == 4 && "start"@.len() == 5 && "end"@.len() == 3);
    }
    lemma_word(side, word);
}

/// `bin` of a width that is written.
proof fn lemma_bin_made(
    first: formal::Json,
    r: formal::Json,
    args: formal::Json,
    width: Duration,
    x: means::Term,
)
    requires
        first == call_json("bin"@, args),
        put_in(first, "width"@, width.formal(), r),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == binned(
            width.0 as int,
        ),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "width" "origin" "from" "open" "call" "args" "lists" "field" "const"];
    lemma_calls("bin"@, args);
    lemma_option(first, "bin"@, args, "width"@, width.formal(), r);
    let deep = lemma_called(r, "bin"@, args, x);
    let n = width.0 as int;
    lemma_length(n);
    assert(get(r, "width"@) == Some(width.formal()));
    assert(get(r, "origin"@) is None);
    assert(form::a_duration(width.formal()) == Some(n)) by {
        reveal(form::a_duration);
    }
    assert(form::number_or_duration(width.formal()) == Some(Value::Duration(n))) by {
        reveal(form::number_or_duration);
    }
    assert(form::amount(width.formal()) == Some(means::Choice::Set(Value::Duration(n)))) by {
        reveal(form::amount);
    }
    reveal(form::function_form);
    reveal(form::bin_form);
}

/// `log` to a base.
proof fn lemma_log_made(
    first: formal::Json,
    r: formal::Json,
    args: formal::Json,
    base: int,
    x: means::Term,
)
    requires
        first == call_json("log"@, args),
        put_in(first, "base"@, formal::Json::Int(base), r),
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && f == (
        means::Function::Log { base: Some(Value::Int(base)) }),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "base" "call" "args" "lists" "field" "const"];
    lemma_calls("log"@, args);
    lemma_option(first, "log"@, args, "base"@, formal::Json::Int(base), r);
    let deep = lemma_called(r, "log"@, args, x);
    reveal(form::function_form);
    reveal(form::log_form);
}

/// The unit an environment takes of the two under this name.
spec fn unit_taken(e: Env, id: Text) -> TextUnit {
    if second(e, id) {
        TextUnit::Char
    } else {
        TextUnit::Utf16
    }
}

/// The case mapping it takes.
spec fn case_taken(e: Env, id: Text) -> Case {
    if second(e, id) {
        Case::Full
    } else {
        Case::Simple
    }
}

// ---- Tests
/// The operator that a test made with this one has.
spec fn asked(op: Op) -> means::Op {
    match op {
        Op::Eq(_) => means::Op::Eq,
        Op::Regex(_, dialect, flags, span) => means::Op::Regex(
            means::Choice::Set(dialect),
            flags@,
            means::Choice::Set(span),
        ),
        _ => means::Op::Cidr,
    }
}

/// Whether a test is read so: of one of the values, by this operator, and nothing more.
spec fn read_as(t: means::Test, op: Op, missing: Truth) -> bool {
    &&& t.matches == means::Choice::Set(Quantor::Any)
    &&& t.elements == means::Choice::Set(Elements::Any)
    &&& t.negated == means::Choice::Set(false)
    &&& t.missing == means::Choice::Set(missing)
    &&& t.both_missing == means::Choice::Set(missing)
    &&& t.convert is None
    &&& op_says(op, t.op)
    &&& case_says(op, t.case)
}

/// Whether an operator is an equality or a pattern, of letters as they are written.
spec fn compares_exactly(op: Op) -> bool {
    match op {
        Op::Eq(None) => true,
        Op::Regex(case, _, _, _) => case.formal() == Case::Exact.formal(),
        _ => false,
    }
}

/// The operator of an equality or of a pattern is the one asked for.
proof fn lemma_asked(op: Op, t: means::Test)
    requires
        compares_exactly(op),
        op_says(op, t.op),
        case_says(op, t.case),
    ensures
        t.op == asked(op),
        t.case == means::Choice::Set(Case::Exact),
{
    Case::Exact.lemma_reads();
    if let Op::Regex(_, dialect, _, span) = op {
        dialect.lemma_reads();
        span.lemma_reads();
    }
}

/// A test compares as one that has only its operator and its letter case.
proof fn lemma_same_compare(e: Env, own: Map<Text, Text>, t: means::Test, op: means::Op, case: Case)
    requires
        t.op == op,
        t.case == means::Choice::Set(case),
        t.convert is None,
    ensures
        forall|a: Value, b: Value| #[trigger]
            compare(e, own, plain(op, case), a, b) == compare(e, own, t, a, b),
{
}

/// A predicate that is made as a test comes to what the test says of the values.
proof fn lemma_test_value(
    w: World,
    r: Predicate,
    made: Predicate,
    of: Term,
    op: Op,
    values: Seq<Term>,
    missing: Truth,
    at: Scope,
    v: Value,
    vals: Seq<Value>,
    so: bool,
)
    requires
        compares(made.formal(), of.formal(), op, each(values), missing.formal()),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(made.formal(), p),
        worth(w, of, at, v),
        all_worth(w, values, at, vals),
        forall|t: means::Test| #[trigger]
            read_as(t, op, missing) ==> (tests_as(w.env, w.module.tokenizers, t, v, vals) is True)
                == so,
    ensures
        true_when(w, r, at, so),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        so,
    ) by {
        lemma_usual(made.formal(), of.formal(), op, each(values), missing.formal(), p);
        missing.lemma_reads();
        let t = p->Test_0;
        assert(read_as(t, op, missing));
        assert(gives(w, t.test, at, v));
        let all = each(values)->List_0;
        assert forall|i: int| 0 <= i < vals.len() implies gives(
            w,
            #[trigger] t.values[i],
            at,
            vals[i],
        ) by {
            assert(all[i] == values[i].formal());
            assert(worth(w, values[i], at, vals[i]));
        }
        lemma_test_comes(w, t, at, v, vals);
        lemma_only_tells(w, p, at, tests_as(w.env, w.module.tokenizers, t, v, vals));
    }
}

/// Whether an address is in one of some networks, each a text.
proof fn lemma_in_networks(
    w: World,
    r: Predicate,
    made: Predicate,
    of: Term,
    values: Seq<Term>,
    at: Scope,
    v: Value,
    vals: Seq<Value>,
)
    requires
        compares(made.formal(), of.formal(), Op::Cidr, each(values), Truth::False.formal()),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(made.formal(), p),
        worth(w, of, at, v),
        all_worth(w, values, at, vals),
        forall|i: int| 0 <= i < vals.len() ==> !((#[trigger] vals[i]) is List),
    ensures
        true_when(
            w,
            r,
            at,
            one_meets(w.env, w.module.tokenizers, means::Op::Cidr, Case::Exact, v, vals),
        ),
{
    hide(compare);
    hide(tests_as);
    lemma_compared(vals);
    let own = w.module.tokenizers;
    let so = one_meets(w.env, own, means::Op::Cidr, Case::Exact, v, vals);
    assert forall|t: means::Test| #[trigger] read_as(t, Op::Cidr, Truth::False) implies (tests_as(
        w.env,
        own,
        t,
        v,
        vals,
    ) is True) == so by {
        lemma_met(w.env, own, t, Op::Cidr, v, vals);
        lemma_same_compare(w.env, own, t, means::Op::Cidr, Case::Exact);
        lemma_same_exists(w.env, own, t, plain(means::Op::Cidr, Case::Exact), listed(one(v)), vals);
    }
    lemma_test_value(w, r, made, of, Op::Cidr, values, Truth::False, at, v, vals, so);
}

/// The same of what another value has: its elements, or itself.
proof fn lemma_in_value(
    w: World,
    r: Predicate,
    made: Predicate,
    of: Term,
    values: Seq<Term>,
    at: Scope,
    v: Value,
    networks: Value,
    op: Op,
)
    requires
        op == Op::Cidr || op == Op::Eq(None),
        compares(made.formal(), of.formal(), op, each(values), Truth::False.formal()),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(made.formal(), p),
        worth(w, of, at, v),
        values.len() == 1,
        worth(w, values[0], at, networks),
    ensures
        true_when(
            w,
            r,
            at,
            one_meets(w.env, w.module.tokenizers, asked(op), Case::Exact, v, listed(one(networks))),
        ),
{
    hide(compare);
    hide(tests_as);
    let own = w.module.tokenizers;
    let vals = seq![networks];
    let so = one_meets(w.env, own, asked(op), Case::Exact, v, listed(one(networks)));
    assert forall|t: means::Test| #[trigger] read_as(t, op, Truth::False) implies (tests_as(
        w.env,
        own,
        t,
        v,
        vals,
    ) is True) == so by {
        lemma_met(w.env, own, t, op, v, vals);
        lemma_same_compare(w.env, own, t, asked(op), Case::Exact);
        lemma_one_list(w.env, own, t, listed(one(v)), networks);
        lemma_same_exists(
            w.env,
            own,
            t,
            plain(asked(op), Case::Exact),
            listed(one(v)),
            listed(one(networks)),
        );
    }
    assert(all_worth(w, values, at, vals));
    lemma_test_value(w, r, made, of, op, values, Truth::False, at, v, vals, so);
}

/// Two tests that compare alike meet alike.
proof fn lemma_same_exists(
    e: Env,
    own: Map<Text, Text>,
    a: means::Test,
    b: means::Test,
    items: Seq<Value>,
    values: Seq<Value>,
)
    requires
        forall|x: Value, y: Value| #[trigger] compare(e, own, b, x, y) == compare(e, own, a, x, y),
    ensures
        (exists|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                a,
                items[i],
                values[j],
            ) is True) == (exists|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                b,
                items[i],
                values[j],
            ) is True),
{
    hide(compare);
    if exists|i: int, j: int|
        0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
            e,
            own,
            a,
            items[i],
            values[j],
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                a,
                items[i],
                values[j],
            ) is True;
        assert(compare(e, own, b, items[i], values[j]) is True);
    }
    if exists|i: int, j: int|
        0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
            e,
            own,
            b,
            items[i],
            values[j],
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                b,
                items[i],
                values[j],
            ) is True;
        assert(compare(e, own, a, items[i], values[j]) is True);
    }
}

/// A test that is false of nothing holds when an element of the value meets one of the
/// others.
proof fn lemma_met(e: Env, own: Map<Text, Text>, t: means::Test, op: Op, v: Value, vals: Seq<Value>)
    requires
        read_as(t, op, Truth::False),
    ensures
        (tests_as(e, own, t, v, vals) is True) == (exists|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < compared_with(vals, Elements::Any).len()
                && #[trigger] compare(
                e,
                own,
                t,
                listed(one(v))[i],
                compared_with(vals, Elements::Any)[j],
            ) is True),
{
    hide(compare);
    reveal(tests_as);
    let against = compared_with(vals, Elements::Any);
    let items = listed(one(v));
    let beside = |a: Value|
        opentide_semantics::truth::any(against.map_values(|b: Value| compare(e, own, t, a, b)));
    assert forall|a: Value|
        (#[trigger] beside(a)) is True == (exists|j: int|
            0 <= j < against.len() && #[trigger] compare(e, own, t, a, against[j]) is True) by {
        lemma_any_of(against.map_values(|b: Value| compare(e, own, t, a, b)));
        let each = against.map_values(|b: Value| compare(e, own, t, a, b));
        if beside(a) is True {
            let j = choose|j: int| 0 <= j < each.len() && (#[trigger] each[j]) is True;
            assert(compare(e, own, t, a, against[j]) is True);
        }
        if exists|j: int|
            0 <= j < against.len() && #[trigger] compare(e, own, t, a, against[j]) is True {
            let j = choose|j: int|
                0 <= j < against.len() && #[trigger] compare(e, own, t, a, against[j]) is True;
            assert(each[j] is True);
        }
    }
    let matching = |a: Value|
        {
            let each = against.map_values(|b: Value| compare(e, own, t, a, b));
            if taken(e, t.matches) is Any {
                opentide_semantics::truth::any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert(matching =~= beside);
    let said = items.map_values(beside);
    lemma_any_of(said);
    if exists|i: int, j: int|
        0 <= i < items.len() && 0 <= j < against.len() && #[trigger] compare(
            e,
            own,
            t,
            items[i],
            against[j],
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < against.len() && #[trigger] compare(
                e,
                own,
                t,
                items[i],
                against[j],
            ) is True;
        assert(beside(items[i]) is True);
        assert(said[i] is True);
    }
    if opentide_semantics::truth::any(said) is True {
        let i = choose|i: int| 0 <= i < said.len() && (#[trigger] said[i]) is True;
        assert(beside(items[i]) is True);
    }
    if !(one(v) is List) {
        assert(items =~= seq![one(v)]);
        assert(said =~= seq![beside(one(v))]);
        assert(said[0] == beside(one(v)));
        lemma_nothing(e, own, t);
    }
    assert(one(v) is Missing ==> !(beside(one(v)) is True)) by {
        lemma_nothing(e, own, t);
    }
    if one(v) is List && items.len() > 0 {
        assert(said =~= one(v)->List_0.map_values(beside));
    }
}

/// Nothing that is missing meets anything.
proof fn lemma_nothing(e: Env, own: Map<Text, Text>, t: means::Test)
    ensures
        forall|b: Value| !(#[trigger] compare(e, own, t, Value::Missing, b) is True),
{
}

/// What `any` says of some.
proof fn lemma_any_of(of: Seq<Truth>)
    ensures
        opentide_semantics::truth::any(of) is True <==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]) is True,
        opentide_semantics::truth::any(of) is False <==> forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]) is False,
{
    if of.contains(Truth::True) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::True;
        assert(of[i] is True);
    } else {
        assert forall|i: int| 0 <= i < of.len() implies !((#[trigger] of[i]) is True) by {
            assert(of.contains(of[i]));
        }
    }
    if of.contains(Truth::Unknown) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::Unknown;
        assert(of[i] is Unknown);
    } else {
        assert forall|i: int| 0 <= i < of.len() implies !((#[trigger] of[i]) is Unknown) by {
            assert(of.contains(of[i]));
        }
    }
}

/// A test that is true of nothing fails only where each element of the value is told not
/// to meet the other.
proof fn lemma_passed(e: Env, own: Map<Text, Text>, t: means::Test, v: Value, x: Value)
    requires
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == means::Choice::Set(Elements::Any),
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::True),
        t.both_missing == means::Choice::Set(Truth::True),
        !(x is Missing),
        !(x is List),
    ensures
        (tests_as(e, own, t, v, seq![x]) is True) == (listed(one(v)).len() == 0 || exists|i: int|
            0 <= i < listed(one(v)).len() && !(#[trigger] compare(
                e,
                own,
                t,
                listed(one(v))[i],
                x,
            ) is False)),
{
    hide(compare);
    reveal(tests_as);
    lemma_compared(seq![x]);
    let against = compared_with(seq![x], Elements::Any);
    assert(against =~= seq![x]);
    let items = listed(one(v));
    let beside = |a: Value|
        opentide_semantics::truth::any(against.map_values(|b: Value| compare(e, own, t, a, b)));
    assert forall|a: Value| #[trigger] beside(a) == compare(e, own, t, a, x) by {
        let each = against.map_values(|b: Value| compare(e, own, t, a, b));
        assert(each =~= seq![compare(e, own, t, a, x)]);
        lemma_any_of(each);
        assert(each[0] == compare(e, own, t, a, x));
    }
    let matching = |a: Value|
        {
            let each = against.map_values(|b: Value| compare(e, own, t, a, b));
            if taken(e, t.matches) is Any {
                opentide_semantics::truth::any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert(matching =~= beside);
    let said = items.map_values(beside);
    lemma_any_of(said);
    assert((opentide_semantics::truth::any(said) is False) == !(exists|i: int|
        0 <= i < items.len() && !(#[trigger] compare(e, own, t, items[i], x) is False))) by {
        if opentide_semantics::truth::any(said) is False {
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] compare(
                e,
                own,
                t,
                items[i],
                x,
            ) is False by {
                assert(said[i] == beside(items[i]));
            }
        } else {
            let i = choose|i: int| 0 <= i < said.len() && !((#[trigger] said[i]) is False);
            assert(said[i] == beside(items[i]));
            assert(!(compare(e, own, t, items[i], x) is False));
        }
    }
    if !(one(v) is List) {
        assert(items =~= seq![one(v)]);
        assert(said =~= seq![beside(one(v))]);
        assert(said[0] == beside(one(v)));
    }
    if one(v) is List && items.len() > 0 {
        assert(said =~= one(v)->List_0.map_values(beside));
    }
}

/// What is compared with a list is its elements.
proof fn lemma_one_list(e: Env, own: Map<Text, Text>, t: means::Test, items: Seq<Value>, of: Value)
    ensures
        (exists|i: int, j: int|
            0 <= i < items.len() && 0 <= j < compared_with(seq![of], Elements::Any).len()
                && #[trigger] compare(
                e,
                own,
                t,
                items[i],
                compared_with(seq![of], Elements::Any)[j],
            ) is True) == (exists|i: int, j: int|
            0 <= i < items.len() && 0 <= j < listed(one(of)).len() && #[trigger] compare(
                e,
                own,
                t,
                items[i],
                listed(one(of))[j],
            ) is True),
{
    hide(compare);
    let against = compared_with(seq![of], Elements::Any);
    let right = listed(one(of));
    if exists|i: int, j: int|
        0 <= i < items.len() && 0 <= j < against.len() && #[trigger] compare(
            e,
            own,
            t,
            items[i],
            against[j],
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < against.len() && #[trigger] compare(
                e,
                own,
                t,
                items[i],
                against[j],
            ) is True;
        super::compared::lemma_meets_elements(e, own, t, items[i], of);
    }
    if exists|i: int, j: int|
        0 <= i < items.len() && 0 <= j < right.len() && #[trigger] compare(
            e,
            own,
            t,
            items[i],
            right[j],
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < right.len() && #[trigger] compare(
                e,
                own,
                t,
                items[i],
                right[j],
            ) is True;
        super::compared::lemma_meets_elements(e, own, t, items[i], of);
    }
}

/// A choice of one, with nothing otherwise, is that one where its condition holds.
proof fn lemma_only_case(
    w: World,
    r: Term,
    when: Predicate,
    then: Term,
    at: Scope,
    so: bool,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, None) && cases_say(
                seq![(when, then)],
                ps,
            )),
        true_when(w, when, at, so),
        worth(w, then, at, v),
    ensures
        worth(
            w,
            r,
            at,
            if so {
                v
            } else {
                Value::Missing
            },
        ),
{
    let u = if so {
        v
    } else {
        Value::Missing
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        let ps = x->Choose_0;
        let written = seq![(when, then)];
        assert(written[0] == (when, then));
        assert(says(when.formal(), ps[0].0));
        assert(says_term(then.formal(), ps[0].1));
        lemma_one_case(w, ps, at, so, v);
    }
}

/// The same of what it is read as.
proof fn lemma_one_case(
    w: World,
    ps: Seq<(means::Predicate, means::Term)>,
    at: Scope,
    so: bool,
    v: Value,
)
    requires
        ps.len() == 1,
        tells(w, ps[0].0, at, so),
        gives(w, ps[0].1, at, v),
    ensures
        gives(
            w,
            means::Term::Choose(ps, None),
            at,
            if so {
                v
            } else {
                Value::Missing
            },
        ),
{
    reveal(tells);
    reveal(gives);
    let x = means::Term::Choose(ps, None);
    let u = if so {
        v
    } else {
        Value::Missing
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(got) && got == u) by {
        opentide_semantics::spelled::lemma_choose(w, ps, None, here);
        assert(alike(here.part(0), at));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
}

} // verus!
