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
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, chosen};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term as value_of_term, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Fraction, NoMatch, OnFail, Quotient, Word as _};
use vstd::prelude::*;

use super::calls::{as_whole, characters, of_count, written_int, written_text};
#[cfg(verus_keep_ghost)]
use super::calls::{
    casting, closed_off, comes, lemma_comes, lemma_core, lemma_named, lemma_names, named,
};
use super::kind::{width, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name};
#[cfg(verus_keep_ghost)]
use super::numbers::throughout;
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::{hidden, same_named};
#[cfg(verus_keep_ghost)]
use super::shared::{inner, lemma_one_listed};
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, is_filtered, is_mapped, lemma_arguments_give, lemma_call_gives, lemma_called,
    lemma_calls, lemma_filtered_made, lemma_mapped_worth, lemma_option, over_each,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Duration, Predicate, Term, int};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_absent, lemma_there, open_json, put_in, says, says_term, terms_say,
};
use crate::placed::{both, not, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::tested::lemma_every_tells;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, one_meets, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_plain_gives, lemma_some_tells, second, tells};

verus! {

/// Whether a term has the value, where there is one, and is where there is one.
pub open spec fn gave(w: World, r: Option<Term>, at: Scope, v: Option<Value>) -> bool {
    match (r, v) {
        (Some(made), Some(v)) => worth(w, made, at, v),
        (None, None) => true,
        _ => false,
    }
}

/// Whether the list that the elements of `intersect` are looked for in is at hand
/// where each element is read too.
pub open spec fn lasting(
    w: World,
    f: Function,
    terms: Seq<Term>,
    here: Scope,
    vs: Seq<Value>,
) -> bool {
    f is Intersect && terms.len() == 2 ==> throughout(w, terms[1], here, vs[1])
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

/// A name that begins with `$` leaves those that a query can name as they are.
proof fn lemma_hidden_added(of: Map<Seq<char>, Value>, name: Seq<char>, v: Value)
    requires
        hidden(name),
    ensures
        same_named(of, of.insert(name, v)),
{
}

/// An element at its place is what has its name.
proof fn lemma_element_named(w: World, written: Term, named: Term, at: Scope, v: Value)
    requires
        forall|t: means::Term| #[trigger]
            says_term(named.formal(), t) ==> says_term(written.formal(), t),
        forall|t: means::Term| #[trigger]
            says_term(written.formal(), t) ==> t == means::Term::Element("$element"@),
        at.elements.contains_key("$element"@),
        at.elements["$element"@] == v,
    ensures
        worth(w, named, at, v),
{
    assert forall|t: means::Term| #[trigger] says_term(named.formal(), t) implies gives(
        w,
        t,
        at,
        v,
    ) by {
        assert(says_term(written.formal(), t));
        lemma_plain_gives(w, t, at, v);
    }
}

/// A filter of each element by whether it is among a second list keeps what is in
/// both.
proof fn lemma_intersected(
    w: World,
    q: Asked,
    r: Term,
    of: Term,
    set: Term,
    written: Term,
    named: Term,
    is_in: Predicate,
    at: Scope,
    u: Value,
    v: Value,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        is_filtered(r, of, "$element"@, is_in),
        worth(w, of, at, u),
        throughout(w, set, at, v),
        forall|t: means::Term| #[trigger]
            says_term(named.formal(), t) ==> says_term(written.formal(), t),
        forall|t: means::Term| #[trigger]
            says_term(written.formal(), t) ==> t == means::Term::Element("$element"@),
        forall|w: World, here: Scope, x: Value, these: Value|
            #![trigger worth(w, named, here, x), worth(w, set, here, these)]
            worth(w, named, here, x) && worth(w, set, here, these) ==> true_when(
                w,
                is_in,
                here,
                one_meets(
                    w.env,
                    w.module.tokenizers,
                    means::Op::Eq,
                    Case::Exact,
                    x,
                    listed(one(these)),
                ),
            ),
    ensures
        worth(w, r, at, meaning::in_both(q, u, v)),
{
    let hold = |x: Value| meaning::meets_one(q, means::Op::Eq, Case::Exact, x, listed(one(v)));
    assert forall|i: int, here: Scope|
        0 <= i < listed(u).len() && alike(here, at) implies true_when(
        w,
        is_in,
        #[trigger] here.element(i as nat, "$element"@, listed(u)[i]),
        hold(listed(u)[i]),
    ) by {
        let e = listed(u)[i];
        let there_ = here.element(i as nat, "$element"@, e);
        reveal_strlit("$element");
        lemma_hidden_added(at.elements, "$element"@, e);
        assert(worth(w, set, there_, v));
        lemma_element_named(w, written, named, there_, e);
    }
    lemma_chosen_worth(w, r, of, "$element"@, is_in, at, u, hold);
    assert(Seq::new(listed(u).len(), |i: int| Value::Bool(hold(listed(u)[i]))) =~= listed(
        u,
    ).map_values(
        |x: Value|
            Value::Bool(meaning::meets_one(q, means::Op::Eq, Case::Exact, x, listed(one(v)))),
    ));
}

/// The same of every event, the list and the second one being read there.
proof fn lemma_intersection(
    lower: Lower<'_, '_>,
    r: Term,
    list: Term,
    others: Term,
    of: Term,
    set: Term,
    written: Term,
    named: Term,
    is_in: Predicate,
)
    requires
        is_filtered(r, of, "$element"@, is_in),
        of.formal() == list.formal(),
        set.formal() == others.formal(),
        forall|t: means::Term| #[trigger]
            says_term(named.formal(), t) ==> says_term(written.formal(), t),
        forall|t: means::Term| #[trigger]
            says_term(written.formal(), t) ==> t == means::Term::Element("$element"@),
        forall|w: World, here: Scope, x: Value, these: Value|
            #![trigger worth(w, named, here, x), worth(w, set, here, these)]
            worth(w, named, here, x) && worth(w, set, here, these) ==> true_when(
                w,
                is_in,
                here,
                one_meets(
                    w.env,
                    w.module.tokenizers,
                    means::Op::Eq,
                    Case::Exact,
                    x,
                    listed(one(these)),
                ),
            ),
    ensures
        forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
            #![trigger lower.fits(q, w, here), worth(w, list, here, u), throughout(w, others, here, v)]
            lower.fits(q, w, here) && worth(w, list, here, u) && throughout(w, others, here, v)
                ==> worth(w, r, here, meaning::in_both(q, u, v)),
{
    assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
        #![trigger lower.fits(q, w, here), worth(w, list, here, u), throughout(w, others, here, v)]
        lower.fits(q, w, here) && worth(w, list, here, u) && throughout(
            w,
            others,
            here,
            v,
        ) implies worth(w, r, here, meaning::in_both(q, u, v)) by {
        assert(worth(w, of, here, u));
        assert(throughout(w, set, here, v)) by {
            assert forall|s: Scope|
                s.row == here.row && same_named(here.elements, s.elements) implies #[trigger] worth(
                w,
                set,
                s,
                v,
            ) by {
                assert(worth(w, others, s, v));
            }
        }
        lemma_intersected(w, q, r, of, set, written, named, is_in, here, u, v);
    }
}

/// Whether something holds for some element of a list, or for every one.
pub open spec fn answered(every: bool, v: Value, hold: spec_fn(Value) -> bool) -> bool {
    !(v is Missing) && if every {
        forall|i: int| 0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i])
    } else {
        exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])
    }
}

/// A term is worth the same in scopes that differ in no more than where they stand.
proof fn lemma_worth_alike(w: World, of: Term, a: Scope, b: Scope, v: Value)
    requires
        worth(w, of, a, v),
        alike(b, a),
    ensures
        worth(w, of, b, v),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        b,
        v,
    ) by {
        assert(gives(w, x, a, v));
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, b) implies (value_of_term(
            w,
            x,
            here,
        ) matches Ok(u) && u == v) by {
            assert(alike(here, a));
        }
    }
}

/// What `split` gives is what its module says of the arguments.
#[verifier::spinoff_prover]
proof fn lemma_split_parted(q: Asked, exact: bool, args: Seq<Part>, vs: Seq<Value>)
    ensures
        meaning::of_array(q, Function::Split(exact), args, vs) == meaning::parted(
            q,
            exact,
            args,
            vs[0],
        ),
{
}

/// What a module says `split` gives where its text and its most are written as it
/// takes them: the text cut at, and the first of the parts where a most is given.
proof fn lemma_parted_is(
    q: Asked,
    exact: bool,
    args: Seq<Part>,
    v: Value,
    between: Text,
    most: Option<int>,
)
    requires
        args.len() == 2 || args.len() == 3,
        meaning::written_text(args[1]) == Some(between),
        meaning::plain_between(between),
        exact || !meaning::has_letters(between),
        most is None <==> args.len() == 2,
        args.len() == 3 ==> meaning::written_int(args[2]) == most && most->0 >= 0,
    ensures
        meaning::parted(q, exact, args, v) == Some(
            match most {
                None => meaning::core(q.env, means::Function::Split, seq![v, Value::Str(between)]),
                Some(n) => meaning::core(
                    q.env,
                    means::Function::Slice,
                    seq![
                        meaning::core(q.env, means::Function::Split, seq![v, Value::Str(between)]),
                        Value::Int(0),
                        Value::Int(n),
                    ],
                ),
            },
        ),
{
}

} // verus!

/// The text that `split` cuts at and the most it gives, where the arguments are
/// written as it takes them.
#[verus_spec(r =>
    ensures
        r is None ==> forall|q: Asked, v: Value| #[trigger] meaning::parted(q, exact, args@, v) is None,
        r is Some ==> {
            let (between, most) = r->0;
            &&& args@.len() == 2 || args@.len() == 3
            &&& meaning::written_text(args@[1]) == Some(between@)
            &&& meaning::plain_between(between@)
            &&& exact || !meaning::has_letters(between@)
            &&& most is None <==> args@.len() == 2
            &&& args@.len() == 3 ==> most is Some && meaning::written_int(args@[2]) == Some(most->0 as int) && most->0 >= 0
        },
)]
fn split_written(exact: bool, args: &[Part]) -> Option<(&str, Option<i64>)> {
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
    Some((between, most))
}

verus! {

/// The count that a `slice` is given, as the values that follow its place.
spec fn counted_by(count: Option<i64>) -> Seq<Value> {
    match count {
        Some(n) => seq![Value::Int(n as int)],
        None => Seq::empty(),
    }
}

/// What `slice` gives, from its place and, where both are written, its count.
proof fn lemma_sliced(q: Asked, args: Seq<Part>, vs: Seq<Value>, from: int, rest: Seq<Value>)
    requires
        args.len() == 2 || args.len() == 3,
        meaning::written_int(args[1]) == Some(from),
        args.len() == 2 ==> rest == Seq::<Value>::empty(),
        args.len() == 3 ==> {
            &&& meaning::written_int(args[2]) is Some
            &&& from >= 0 && meaning::written_int(args[2])->0 >= 0
            &&& rest == seq![
                Value::Int(
                    if meaning::written_int(args[2])->0 < from {
                        0
                    } else {
                        meaning::written_int(args[2])->0 - from
                    },
                ),
            ]
        },
    ensures
        meaning::of_array(q, Function::Slice, args, vs) == Some(
            meaning::core(q.env, means::Function::Slice, seq![vs[0], Value::Int(from)] + rest),
        ),
{
}

/// The division that gives a real.
spec fn real_quotient() -> means::Function {
    means::Function::Divide { result: means::Choice::Set(Quotient::Real) }
}

/// The call of it, as it is written, is read as it.
proof fn lemma_quotient_made(
    first: formal::Json,
    r: formal::Json,
    args: formal::Json,
    x: means::Term,
)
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

/// The sum of the numbers of a list, and 0 where it has none.
spec fn sum_of(e: Env, v: Value) -> Value {
    let numbers = if v is Missing {
        Value::Missing
    } else {
        meaning::numbers_in(v)
    };
    let sum = meaning::core(e, means::Function::ListSum, seq![numbers]);
    if sum is Missing {
        Value::Int(0)
    } else {
        sum
    }
}

/// The mean of a list.
spec fn mean_of(e: Env, v: Value) -> Value {
    meaning::or_nan(
        meaning::core(
            e,
            real_quotient(),
            seq![
                meaning::core(e, means::Function::ListSum, seq![v]),
                meaning::core(e, means::Function::Size, seq![v]),
            ],
        ),
    )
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

/// The list of one value is not there where the value is none, and is there where it is
/// an empty list.
proof fn lemma_listed_there(e: Env, v: Value)
    ensures
        there(meaning::core(e, means::Function::List, seq![v])) == !(v is Missing),
{
    lemma_one_listed(v);
    reveal(call);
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
pub(super) proof fn lemma_capture_core(
    e: Env,
    f: means::Function,
    g: means::Function,
    values: Seq<Value>,
)
    requires
        f matches means::Function::Capture {
            pattern,
            flags,
            dialect,
            case,
            group,
            no_match,
            all,
            max,
        },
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

/// What `list_filter` keeps of a value: of no value, none.
pub open spec fn filtered(v: Value, hold: spec_fn(Value) -> bool) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(
            chosen(listed(v), Seq::new(listed(v).len(), |i: int| Value::Bool(hold(listed(v)[i])))),
        )
    }
}

/// The call gives that where the condition says it of each element.
proof fn lemma_keeps(
    e: Env,
    name: Text,
    condition: Box<means::Predicate>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        forall|i: int|
            0 <= i < listed(v).len() ==> #[trigger] inner(i, listed(v)[i]) == Ok::<Value, Stop>(
                Value::Bool(hold(listed(v)[i])),
            ),
    ensures
        call(e, means::Function::ListFilter { name, condition }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(filtered(v, hold)),
{
    reveal(call);
    reveal(opentide_semantics::function::function);
    assert(seq![v][0] == v);
    let g = |i: int| inner(i, listed(v)[i]);
    lemma_each(listed(v).len(), g);
    if let Ok(of) = each_fate(listed(v).len(), g) {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] == Value::Bool(
            hold(listed(v)[i]),
        ) by {
            assert(g(i) == Ok::<Value, Stop>(of[i]));
        }
        assert(of =~= Seq::new(listed(v).len(), |i: int| Value::Bool(hold(listed(v)[i]))));
    }
}

/// A filtered list is worth the elements that the predicate holds for.
pub proof fn lemma_chosen_worth(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) ==> true_when(
                w,
                holds,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        worth(w, r, at, filtered(v, hold)),
{
    let kept = filtered(v, hold);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        kept,
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let p = g->condition;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            g,
            seq![v],
            false,
            inner_of(w, g, here),
        ) == Ok::<Value, Stop>(kept) by {
            let inner = inner_of(w, g, here);
            assert forall|i: int| 0 <= i < listed(v).len() implies #[trigger] inner(i, listed(v)[i])
                == Ok::<Value, Stop>(Value::Bool(hold(listed(v)[i]))) by {
                let there = here.element(i as nat, name, listed(v)[i]);
                assert(true_when(w, holds, there, hold(listed(v)[i])));
                assert(tells(w, *p, there, hold(listed(v)[i])));
                reveal(tells);
                assert(alike(there, there));
            }
            lemma_keeps(w.env, name, p, v, inner, hold);
        }
        lemma_call_gives(w, g, xs, at, seq![v], kept);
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

/// How many groups a pattern has, as Java reads it: its parentheses that a backslash does
/// not escape and that are in no class, but for those that begin with `(?` and are no
/// named group.
#[verus_spec(r => ensures r == meaning::groups(of@))]
pub fn groups(of: &str) -> usize {
    let letters = characters(of);
    let mut i = 0;
    let mut count: usize = 0;
    // The classes that a character is in, whether it is the first of the last one, and
    // whether it is between `\Q` and `\E`.
    let mut classes: usize = 0;
    let mut first = false;
    let mut quoted = false;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == of@,
            count <= i,
            classes <= i,
            meaning::groups(of@) == count + meaning::groups_from(of@.skip(i as int), meaning::Within { classes: classes as nat, first, quoted }),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        let c = letters[i];
        let (one, two, three) = (
            after(letters.as_slice(), i, 1),
            after(letters.as_slice(), i, 2),
            after(letters.as_slice(), i, 3),
        );
        proof! {
            let rest = of@.skip(i as int);
            assert(rest.len() == of@.len() - i && rest[0] == of@[i as int]);
            assert(rest.skip(1) =~= of@.skip(i + 1));
            if i + 2 <= of@.len() {
                assert(rest.skip(2) =~= of@.skip(i + 2));
            }
        }
        let mut width = 1;
        if quoted {
            if c == '\\' && one == 'E' {
                quoted = false;
                width = 2;
            } else {
                first = false;
            }
        } else if c == '\\' {
            if letters.len() - i == 1 {
                return count;
            }
            if one == 'Q' {
                quoted = true;
            } else {
                first = false;
            }
            width = 2;
        } else if c == '[' {
            classes += 1;
            first = true;
            if one == '^' {
                width = 2;
            }
        } else {
            if classes > 0 {
                if c == ']' && !first {
                    classes -= 1;
                }
            } else if c == '('
                && (one != '?'
                    || two == '<' && three != '=' && three != '!' && letters.len() - i > 3)
            {
                count += 1;
            }
            first = false;
        }
        i += width;
    }
    proof! { assert(of@.skip(i as int) =~= Seq::empty()); }
    count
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
    let signs = characters("\\.*+?()[]{}|^$");
    proof! {
        reveal_strlit("\\.*+?()[]{}|^$");
        assert(signs@ == "\\.*+?()[]{}|^$"@);
    }
    if letters.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == of@,
            signs@ == "\\.*+?()[]{}|^$"@,
            forall|k: int| 0 <= k < i ==> !("\\.*+?()[]{}|^$"@.contains(#[trigger] of@[k])),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        if among_these(letters[i], signs.as_slice()) {
            proof! { assert("\\.*+?()[]{}|^$"@.contains(of@[i as int])); }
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

    /// Whether there is no value: an empty list is one.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, v is Missing),
    )]
    pub(super) fn is_null(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of; }
        let one = vec![of];
        proof_decl! { let ghost counted = one@; }
        proof! { lemma_names(); }
        let listed = self.applied("list", one, at);
        proof_decl! { let ghost count = listed; }
        let some = present(self.s, listed, at);
        proof_decl! { let ghost is_some = some; }
        let r = not(self.s, some, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies true_when(w, r, here, v is Missing) by {
                assert(worth(w, counted[0], here, v));
                assert(all_worth(w, counted, here, seq![v]));
                let n = meaning::core(w.env, means::Function::List, seq![v]);
                assert(worth(w, count, here, n));
                lemma_listed_there(w.env, v);
                assert(true_when(w, is_some, here, there(n)));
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

    /// Whether every element of a list is a number, or, where that is allowed, null. So
    /// it says of what is no value too.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                    ==> true_when(w, r, here, v is Missing || meaning::all_numbers(or_null, listed(v))),
    )]
    fn numbers_only(&self, or_null: bool, list: &Term, at: ByteSpan) -> Predicate {
        let element = Term::element("$element");
        proof_decl! { let ghost written = element; }
        let element = term(self.s, element, at);
        proof_decl! { let ghost named = element; }
        let again = element.again();
        proof_decl! { let ghost named_again = again; }
        let number = self.typed_number(element, at);
        proof_decl! { let ghost is_one = number; }
        let other = not(self.s, number, at);
        proof_decl! { let ghost is_other = other; }
        let other = if or_null {
            let some = present(self.s, again, at);
            both(self.s, some, other, at)
        } else {
            other
        };
        proof_decl! { let ghost strays = other; }
        let looked = list.again();
        proof_decl! { let ghost looked_at = looked; }
        let some = Predicate::some(looked, "$element", other);
        proof_decl! { let ghost asked = some; }
        let some = put(self.s, some, at);
        proof_decl! { let ghost has_other = some; }
        let r = not(self.s, some, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                implies true_when(w, r, here, v is Missing || meaning::all_numbers(or_null, listed(v))) by {
                let hold = |x: Value| !(meaning::is_number(x) || or_null && !there(x));
                let some_other = !(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
                assert(worth(w, looked_at, here, v));
                assert(true_when(w, has_other, here, some_other)) by {
                    assert forall|p: means::Predicate| #[trigger] says(has_other.formal(), p) implies tells(w, p, here, some_other) by {
                        assert(says(asked.formal(), p));
                        let x = p->Some_0;
                        let meets = *p->Some_2;
                        assert(says_term(looked_at.formal(), x));
                        assert(gives(w, x, here, v));
                        assert forall|i: int, at_: Scope| 0 <= i < listed(v).len() && alike(at_, here) implies tells(w, meets, #[trigger] at_.element(i as nat, "$element"@, listed(v)[i]), hold(listed(v)[i])) by {
                            let e = listed(v)[i];
                            let there_ = at_.element(i as nat, "$element"@, e);
                            lemma_element_named(w, written, named, there_, e);
                            assert(worth(w, named_again, there_, e));
                            assert(true_when(w, is_one, there_, e is Int || e is Real));
                            assert(true_when(w, is_other, there_, !meaning::is_number(e)));
                            assert(true_when(w, strays, there_, hold(e)));
                        }
                        lemma_some_tells(w, x, "$element"@, meets, here, v, hold);
                    }
                }
                assert(some_other == !(v is Missing || meaning::all_numbers(or_null, listed(v)))) by {
                    if some_other {
                        let i = choose|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
                        assert(!(meaning::is_number(listed(v)[i]) || or_null && !there(listed(v)[i])));
                    }
                    if !(v is Missing) && !meaning::all_numbers(or_null, listed(v)) {
                        let i = choose|i: int| 0 <= i < listed(v).len() && !(meaning::is_number(#[trigger] listed(v)[i]) || or_null && !there(listed(v)[i]));
                        assert(hold(listed(v)[i]));
                    }
                }
            }
        }
        r
    }

    /// The sum of the numbers of a list, 0 where it has none.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                    ==> worth(w, r, here, sum_of(w.env, v)),
    )]
    fn total(&self, list: &Term, at: ByteSpan) -> Term {
        let element = Term::element("$element");
        proof_decl! { let ghost written = element; }
        let element = term(self.s, element, at);
        proof_decl! { let ghost named = element; }
        let number = self.typed_number(element, at);
        proof_decl! { let ghost is_one = number; }
        let own = list.again();
        proof_decl! { let ghost held = own; }
        let numbers = self.each_kept(own, "$element", number, at);
        proof_decl! { let ghost some = numbers; }
        let of = vec![numbers];
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let sum = self.applied("list_sum", of, at);
        let none = self.constant(Constant::Int(0), at);
        proof_decl! { let ghost (added, zero) = (sum, none); }
        let r = self.or_value(sum, none, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                implies worth(w, r, here, sum_of(w.env, v)) by {
                let hold = |x: Value| meaning::is_number(x);
                assert(worth(w, held, here, v));
                assert forall|i: int, h: Scope| 0 <= i < listed(v).len() && alike(h, here)
                    implies true_when(w, is_one, #[trigger] h.element(i as nat, "$element"@, listed(v)[i]), hold(listed(v)[i])) by {
                    lemma_element_named(w, written, named, h.element(i as nat, "$element"@, listed(v)[i]), listed(v)[i]);
                }
                let kept = filtered(v, hold);
                assert(worth(w, some, here, kept));
                assert(!(v is Missing) ==> kept == meaning::numbers_in(v)) by {
                    assert(Seq::new(listed(v).len(), |i: int| Value::Bool(hold(listed(v)[i])))
                        =~= Seq::new(listed(v).len(), |i: int| Value::Bool(meaning::is_number(listed(v)[i]))));
                }
                assert(worth(w, given[0], here, kept));
                assert(all_worth(w, given, here, seq![kept]));
                assert(worth(w, added, here, meaning::core(w.env, means::Function::ListSum, seq![kept])));
                assert(worth(w, zero, here, Value::Int(0)));
            }
        }
        r
    }

    /// `sum(list)` and `mean(list)`: over the numbers of the list, `NaN` where one is no
    /// number. The sum of nulls and of none is 0.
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
        let numbers = self.numbers_only(!mean, &of_shared.read, at);
        proof_decl! { let ghost all_are = numbers; }
        let one = vec![of_shared.read.again()];
        let two = vec![of_shared.read.again()];
        proof_decl! { let ghost (added, counted) = (one@, two@); }
        proof! { lemma_names(); }
        let size = self.applied("size", two, at);
        proof_decl! { let ghost count = size; }
        let (value, none) = if mean {
            let sum = self.applied("list_sum", one, at);
            proof_decl! { let ghost sum_term = sum; }
            let ratio = self.quotient(sum, &size, at);
            proof_decl! { let ghost ratio_term = ratio; }
            let value = self.or_nan(ratio, at);
            proof! {
                assert forall|q: Asked, w: World, within: Scope, v: Value|
                    #![trigger self.fits(q, w, within), worth(w, shared.read, within, v)]
                    self.fits(q, w, within) && worth(w, shared.read, within, v)
                    implies worth(w, value, within, mean_of(w.env, v)) by {
                    let s = meaning::core(w.env, means::Function::ListSum, seq![v]);
                    let n = meaning::core(w.env, means::Function::Size, seq![v]);
                    assert(worth(w, added[0], within, v) && worth(w, counted[0], within, v));
                    assert(all_worth(w, added, within, seq![v]));
                    assert(all_worth(w, counted, within, seq![v]));
                    assert(worth(w, sum_term, within, s));
                    assert(worth(w, count, within, n));
                    assert(worth(w, ratio_term, within, meaning::core(w.env, real_quotient(), seq![s, n])));
                }
            }
            (value, self.constant(Constant::Missing, at))
        } else {
            (self.total(&of_shared.read, at), size)
        };
        proof_decl! { let ghost (of_them, of_none) = (value, none); }
        let word = self.plain_text("NaN", at);
        proof_decl! { let ghost nan = word; }
        let number = self.choose(numbers, value, word, at);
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
                reveal_strlit("$list");
                assert(self.fits(q, w, within));
                lemma_size_of_none(w.env);
                assert(true_when(w, when, within, there(v)));
                let numeric = v is Missing || meaning::all_numbers(!mean, listed(v));
                assert(true_when(w, all_are, within, numeric));
                let n = meaning::core(w.env, means::Function::Size, seq![v]);
                assert(worth(w, counted[0], within, v));
                assert(all_worth(w, counted, within, seq![v]));
                assert(worth(w, count, within, n));
                assert(worth(w, of_none, within, if mean { Value::Missing } else { n }));
                assert(worth(w, nan, within, Value::Str("NaN"@)));
                let found = if mean { mean_of(w.env, v) } else { sum_of(w.env, v) };
                assert(worth(w, of_them, within, found));
                let number_or_not = if numeric { found } else { Value::Str("NaN"@) };
                assert(worth(w, or_not, within, number_or_not));
                assert(worth(w, picked, within, if there(v) {
                    number_or_not
                } else if mean {
                    Value::Missing
                } else {
                    n
                }));
            }
        }
        r
    }

    /// `min(list)` and `max(list)`: the first or the last of the list in order, `NaN`
    /// where an element is no number.
    #[verus_spec(r =>
        requires
            f is ListMin || f is ListMax,
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                    ==> worth(w, r, here, meaning::over_numbers(q.env, f, v)),
    )]
    fn ended(&self, f: Function, list: &Term, at: ByteSpan) -> Term {
        let end: i64 = if matches!(f, Function::ListMin) {
            0
        } else {
            -1
        };
        let own = list.again();
        proof_decl! { let ghost held = own; }
        let of_shared = self.share(own, "$list", at);
        proof_decl! { let ghost shared = of_shared; }
        let first_read = of_shared.read.again();
        proof_decl! { let ghost first_term = first_read; }
        let there_is = present(self.s, first_read, at);
        let numbers = self.numbers_only(false, &of_shared.read, at);
        proof_decl! { let ghost all_are = numbers; }
        let sorting = vec![of_shared.read.again()];
        proof_decl! { let ghost sorted_of = sorting@; }
        proof! { lemma_names(); }
        let sorted = self.applied("list_sort", sorting, at);
        let place = self.constant(Constant::Int(end), at);
        proof_decl! { let ghost (in_order, which) = (sorted, place); }
        let getting = vec![sorted, place];
        proof_decl! { let ghost got_of = getting@; }
        let found = self.applied("get", getting, at);
        proof_decl! { let ghost got = found; }
        let none = self.constant(Constant::Missing, at);
        proof_decl! { let ghost no_number = none; }
        let value = self.choose(numbers, found, none, at);
        proof_decl! { let ghost kept = value; }
        let value = self.or_nan(value, at);
        proof_decl! { let ghost or_not = value; }
        let missing = self.constant(Constant::Missing, at);
        proof_decl! { let ghost no_list = missing; }
        let chosen = self.choose(there_is, value, missing, at);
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
                reveal_strlit("$list");
                assert(self.fits(q, w, within));
                assert(true_when(w, when, within, there(v)));
                let numeric = v is Missing || meaning::all_numbers(false, listed(v));
                assert(true_when(w, all_are, within, numeric));
                let in_order_of = meaning::core(w.env, means::Function::ListSort, seq![v]);
                assert(worth(w, sorted_of[0], within, v));
                assert(all_worth(w, sorted_of, within, seq![v]));
                assert(worth(w, in_order, within, in_order_of));
                let places = seq![in_order_of, Value::Int(end as int)];
                assert(worth(w, which, within, places[1]));
                assert(worth(w, got_of[0], within, places[0]));
                assert(worth(w, got_of[1], within, places[1]));
                assert(all_worth(w, got_of, within, places));
                let last = meaning::core(w.env, means::Function::Get, places);
                assert(worth(w, got, within, last));
                assert(worth(w, no_number, within, Value::Missing));
                let number_or_not = if numeric { last } else { Value::Missing };
                assert(worth(w, kept, within, number_or_not));
                assert(worth(w, or_not, within, meaning::or_nan(number_or_not)));
                assert(worth(w, no_list, within, Value::Missing));
                assert(worth(w, picked, within, if there(v) { meaning::or_nan(number_or_not) } else { Value::Missing }));
            }
        }
        r
    }

    /// `get(list, index)`: a computed index is a whole number, its fraction cut.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Get, args@, vs)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn got(&self, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        if args.len() != 2 {
            return None;
        }
        let place = if written_int(&args[1]).is_some() {
            terms[1].again()
        } else {
            as_whole(&terms[1])
        };
        proof_decl! { let ghost index = place; }
        let of = vec![terms[0].again(), place];
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let r = self.applied("get", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies gave(w, Some(r), here, meaning::of_array(q, Function::Get, args@, vs)) by {
                assert(worth(w, terms@[0], here, vs[0]) && worth(w, terms@[1], here, vs[1]));
                let values = seq![vs[0], meaning::index(w.env, args@[1], vs[1])];
                assert(worth(w, index, here, values[1]));
                assert(worth(w, given[0], here, values[0]));
                assert(worth(w, given[1], here, values[1]));
                assert(all_worth(w, given, here, values));
            }
        }
        Some(r)
    }

    /// `array_to_json(list)`: what has one element, read from a column, is that element, so
    /// it is made a list again.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::ToJson, args@, vs)),
    )]
    fn written_json(&self, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        if args.len() != 1 {
            return None;
        }
        let list = self.cut(&terms[0], 0, None, at);
        proof_decl! { let ghost whole = list; }
        let of = vec![list];
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let r = self.applied("to_json", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies gave(w, Some(r), here, meaning::of_array(q, Function::ToJson, args@, vs)) by {
                assert(worth(w, terms@[0], here, vs[0]));
                let from = seq![vs[0], Value::Int(0)];
                assert(from + counted_by(None) =~= from);
                let u = meaning::core(w.env, means::Function::Slice, from);
                assert(worth(w, whole, here, u));
                assert(worth(w, given[0], here, u));
                assert(all_worth(w, given, here, seq![u]));
            }
        }
        Some(r)
    }

    /// `intersect(list, other)`: the elements of the first that are in the second too.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, u), throughout(w, *others, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, u) && throughout(w, *others, here, v)
                    ==> worth(w, r, here, meaning::in_both(q, u, v)),
    )]
    fn intersect(&self, list: &Term, others: &Term, at: ByteSpan) -> Term {
        let element = Term::element("$element");
        proof_decl! { let ghost written = element; }
        let element = term(self.s, element, at);
        proof_decl! { let ghost named = element; }
        let values = others.again();
        proof_decl! { let ghost set = values; }
        let in_other = self.among(element, values, at);
        proof_decl! { let ghost is_in = in_other; }
        let own = list.again();
        proof_decl! { let ghost held = own; }
        let args = vec![own];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("list_filter", args);
        proof_decl! { let ghost a = first; }
        let second = first.with("as", "$element");
        proof_decl! { let ghost b = second; }
        let made = second.with("where", in_other);
        proof_decl! { let ghost kept = made; }
        let r = term(self.s, made, at);
        proof! {
            assert(given =~= seq![held]);
            lemma_filtered_made(a, b, kept, held, "$element"@, is_in);
            assert(is_filtered(r, held, "$element"@, is_in)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(kept.formal(), x) by {}
            }
            lemma_intersection(*self, r, *list, *others, held, set, written, named, is_in);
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

    /// The function of one element applied to each: a list of what it makes.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, f: spec_fn(Value) -> Value|
                #![trigger worth(w, list, here, v), over_each(v, f)]
                worth(w, list, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> worth(w, make, #[trigger] h.element(i as nat, name@, listed(v)[i]), f(listed(v)[i])))
                    ==> worth(w, r, here, over_each(v, f)),
    )]
    pub(super) fn each_made(&self, list: Term, name: &str, make: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (list, make); }
        let over = mapped(list, name, make);
        proof_decl! { let ghost written = over; }
        let r = term(self.s, over, at);
        proof! {
            assert(is_mapped(r, held, name@, said)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(written.formal(), x) by {}
            }
            assert forall|w: World, here: Scope, v: Value, f: spec_fn(Value) -> Value|
                #![trigger worth(w, held, here, v), over_each(v, f)]
                worth(w, held, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> worth(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), f(listed(v)[i])))
                implies worth(w, r, here, over_each(v, f)) by {
                assert forall|i: int| 0 <= i < listed(v).len() implies worth(w, said, here.element(0, name@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                    assert(alike(here, here));
                    let at_ = here.element(i as nat, name@, listed(v)[i]);
                    assert(worth(w, said, at_, f(listed(v)[i])));
                    lemma_worth_alike(w, said, at_, here.element(0, name@, listed(v)[i]), f(listed(v)[i]));
                }
                lemma_mapped_worth(w, r, held, name@, said, here, v, f);
            }
        }
        r
    }

    /// The elements of a list that the function of one element holds for.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, list, here, v), filtered(v, hold)]
                worth(w, list, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> true_when(w, meets, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])))
                    ==> worth(w, r, here, filtered(v, hold)),
    )]
    pub(super) fn each_kept(&self, list: Term, name: &str, meets: Predicate, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (list, meets); }
        let args = vec![list];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("list_filter", args);
        proof_decl! { let ghost a = first; }
        let second = first.with("as", name);
        proof_decl! { let ghost b = second; }
        let made = second.with("where", meets);
        proof_decl! { let ghost written = made; }
        let r = term(self.s, made, at);
        proof! {
            assert(given =~= seq![held]);
            lemma_filtered_made(a, b, written, held, name@, said);
            assert(is_filtered(r, held, name@, said)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(written.formal(), x) by {}
            }
            assert forall|w: World, here: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, held, here, v), filtered(v, hold)]
                worth(w, held, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> true_when(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])))
                implies worth(w, r, here, filtered(v, hold)) by {
                lemma_chosen_worth(w, r, held, name@, said, here, v, hold);
            }
        }
        r
    }

    /// Whether the function of one element holds for some element of a list, or for
    /// every one. Of no list, neither does.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, list, here, v), answered(every, v, hold)]
                worth(w, list, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> true_when(w, meets, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])))
                    ==> true_when(w, r, here, answered(every, v, hold)),
    )]
    pub(super) fn each_asked(
        &self,
        every: bool,
        list: Term,
        name: &str,
        meets: Predicate,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (held, said) = (list, meets); }
        let asked = if every {
            Predicate::every(list, name, meets)
        } else {
            Predicate::some(list, name, meets)
        };
        proof_decl! { let ghost written = asked; }
        let r = put(self.s, asked, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, held, here, v), answered(every, v, hold)]
                worth(w, held, here, v) && (forall|i: int, h: Scope|
                    0 <= i < listed(v).len() && alike(h, here) ==> true_when(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])))
                implies true_when(w, r, here, answered(every, v, hold)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, answered(every, v, hold)) by {
                    assert(says(written.formal(), p));
                    let x = if every { p->Every_0 } else { p->Some_0 };
                    let each = if every { *p->Every_2 } else { *p->Some_2 };
                    assert(says_term(held.formal(), x));
                    assert(says(said.formal(), each));
                    assert(gives(w, x, here, v));
                    assert forall|i: int, h: Scope| 0 <= i < listed(v).len() && alike(h, here) implies tells(w, each, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])) by {
                        assert(true_when(w, said, h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])));
                    }
                    if every {
                        lemma_every_tells(w, x, name@, each, here, v, hold);
                    } else {
                        lemma_some_tells(w, x, name@, each, here, v, hold);
                    }
                }
            }
        }
        r
    }

    /// The elements of a list from a place on, and so many of them where that is said.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                    ==> worth(w, r, here, meaning::core(w.env, means::Function::Slice, seq![v, Value::Int(from as int)] + counted_by(count))),
    )]
    fn cut(&self, list: &Term, from: i64, count: Option<i64>, at: ByteSpan) -> Term {
        let start = self.constant(Constant::Int(from), at);
        proof_decl! { let ghost first = start; }
        let own = list.again();
        proof_decl! { let ghost held = own; }
        let mut of = vec![own, start];
        if let Some(count) = count {
            of.push(self.constant(Constant::Int(count), at));
        }
        proof_decl! { let ghost given = of@; }
        proof! { lemma_names(); }
        let r = self.applied("slice", of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, *list, here, v)]
                self.fits(q, w, here) && worth(w, *list, here, v)
                implies worth(w, r, here, meaning::core(w.env, means::Function::Slice, seq![v, Value::Int(from as int)] + counted_by(count))) by {
                let values = seq![v, Value::Int(from as int)] + counted_by(count);
                assert(worth(w, held, here, v));
                assert(worth(w, given[0], here, values[0]));
                assert(worth(w, given[1], here, values[1]));
                if count is Some {
                    assert(worth(w, given[2], here, values[2]));
                }
                assert(all_worth(w, given, here, values));
            }
        }
        r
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
        let r = self.cut(&terms[0], from, count, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                implies gave(w, Some(r), here, meaning::of_array(q, Function::Slice, args@, vs)) by {
                assert(worth(w, terms@[0], here, vs[0]));
                lemma_sliced(q, args@, vs, from as int, counted_by(count));
            }
        }
        Some(r)
    }

    /// `split(x, between)`, and with the most it gives: at a text with no sign of a
    /// regular expression, and none whose letters may be of either case.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, Function::Split(exact), args@, vs)),
    )]
    // Near the solver's limit on CI's Linux runner after #5765 (twenty units
    // were not enough there; it passed at the default in a whole-crate run on
    // arm64 macOS).
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
    fn split(&self, exact: bool, args: &[Part], terms: &[Term], at: ByteSpan) -> Option<Term> {
        #[expect(
            clippy::question_mark,
            reason = "the proof before the return is not Rust"
        )]
        let Some((between, most)) = split_written(exact, args) else {
            proof! {
                assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                    #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                    self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    implies meaning::of_array(q, Function::Split(exact), args@, vs) is None by {
                    lemma_split_parted(q, exact, args@, vs);
                }
            }
            return None;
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
            proof! {
                assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                    #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                    self.fits(q, w, here) && all_worth(w, terms@, here, vs)
                    implies gave(w, Some(all), here, meaning::of_array(q, Function::Split(exact), args@, vs)) by {
                    lemma_split_parted(q, exact, args@, vs);
                    lemma_parted_is(q, exact, args@, vs[0], between@, None);
                }
            }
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
                lemma_split_parted(q, exact, args@, vs);
                lemma_parted_is(q, exact, args@, vs[0], between@, Some(most as int));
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
        let group: i64 = if groups(pattern) > 0 { 1 } else { 0 };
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

    /// `percent_of_total`, from the value and the sum of its column.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
            f is Percent,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && lasting(w, f, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, f, args@, vs)),
    )]
    fn part_of_all(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Term> {
        match f {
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
            _ => None,
        }
    }

    /// `intersect`, from the two lists.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
            f is Intersect,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && lasting(w, f, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, f, args@, vs)),
    )]
    fn in_both_lists(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Term> {
        match f {
            Function::Intersect => {
                if args.len() != 2 {
                    return None;
                }
                let r = self.intersect(&terms[0], &terms[1], at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                        #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                        self.fits(q, w, here) && all_worth(w, terms@, here, vs) && lasting(w, f, terms@, here, vs)
                        implies worth(w, r, here, meaning::in_both(q, vs[0], vs[1])) by {
                        assert(worth(w, terms@[0], here, vs[0]));
                    }
                }
                Some(r)
            }
            _ => None,
        }
    }

    /// The sum, the mean, the least and the greatest of a list.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
            f is ListSum || f is ListMean || f is ListMin || f is ListMax,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && lasting(w, f, terms@, here, vs)
                    ==> gave(w, r, here, meaning::of_array(q, f, args@, vs)),
    )]
    fn of_one_list(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Term> {
        match f {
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
            Function::ListMin | Function::ListMax => {
                if args.len() != 1 {
                    return None;
                }
                let r = self.ended(f, &terms[0], at);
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
            _ => None,
        }
    }

    /// A function of an array, or one that makes an array.
    #[verus_spec(r =>
        requires
            terms@.len() == args@.len(),
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && lasting(w, f, terms@, here, vs)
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
            Function::Percent => self.part_of_all(f, args, terms, at),
            Function::Intersect => self.in_both_lists(f, args, terms, at),
            Function::List => {
                if !literals(args) {
                    return None;
                }
                of_count("list", args.len(), args, terms)
            }
            Function::Size => of_count("size", 1, args, terms),
            Function::Distinct => of_count("list_distinct", 1, args, terms),
            Function::Sorted => of_count("list_sort", 1, args, terms),
            Function::Get => self.got(args, terms, at),
            Function::Concat => of_count("list_concat", 2, args, terms),
            Function::FromJson => of_count("parse_json", 1, args, terms),
            Function::ToJson => self.written_json(args, terms, at),
            Function::ListSum | Function::ListMean | Function::ListMin | Function::ListMax => {
                self.of_one_list(f, args, terms, at)
            }
            Function::Matches(exact) => self.matches(exact, args, terms, at),
            Function::Join => self.joined_list(args, terms, at),
            Function::Slice => self.slice(args, terms, at),
            Function::Split(exact) => self.split(exact, args, terms, at),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{groups, has_letters};

    /// A parenthesis in a class or between `\Q` and `\E` is itself, and a `]` that is the
    /// first of its class closes none.
    #[test]
    fn groups_are_counted_as_java_reads_them() {
        for (pattern, count) in [
            ("", 0),
            ("a(b)(c(d))", 3),
            (r"\((a)\)", 1),
            ("(?:a)(?=b)(?i)(?<!c)(?<=d)", 0),
            ("(?<name>a)", 1),
            ("(?<", 0),
            ("[(](a)", 1),
            ("[](](a)", 1),
            ("[^](](a)", 1),
            ("[^^(](a)", 1),
            ("[a[(](](a)", 1),
            ("[a&&[^(]](a)", 1),
            (r"[\](](a)", 1),
            (r"\Q(\E(a)", 1),
            (r"[\Q](\E(](a)", 1),
            (r"\Q(a)", 0),
            ("(a)\\", 1),
        ] {
            assert_eq!(groups(pattern), count, "{pattern}");
        }
    }

    #[test]
    fn a_letter_is_of_any_alphabet() {
        for (text, has) in [("", false), (", 0-9_", false), ("1a", true), ("é", true)] {
            assert_eq!(has_letters(text), has, "{text}");
        }
    }
}
