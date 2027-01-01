//! What the calls of [`super`] are read as, and what the functions they name give.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_part, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, Open};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self, cast};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{DatePart, Fraction, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, lemma_under, open_json, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::millis;
#[cfg(verus_keep_ghost)]
use super::super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{nanos_of, part_value};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::window_value;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names that reading a call of a function tells apart.
#[cfg(verus_keep_ghost)]
macro_rules! call_names {
    () => {
        letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "field" "const" "part" "zone" "format" "on_fail" "missing"]
    };
}

verus! {

/// What the zone of a call is read as is the text `target`: whichever way the
/// option is read.
pub open spec fn reads_as(w: World, zone: formal::Json, target: Text) -> bool {
    forall|c: means::Choice<Text>| form::name_option(zone) == Some(c) ==> taken(w.env, c) == target
}

/// A zone written as a text that is not empty is that text.
pub proof fn lemma_set_zone(w: World, zone: Text)
    requires
        zone.len() > 0,
    ensures
        reads_as(w, formal::Json::Str(zone), zone),
{
    assert forall|c: means::Choice<Text>|
        form::name_option(formal::Json::Str(zone)) == Some(c) implies taken(w.env, c) == zone by {
        reveal_strlit("open");
        assert(!opentide_semantics::canonical::has_key(formal::Json::Str(zone), "open"@));
        assert(c == means::Choice::Set(zone));
    }
}

/// A zone that is open for any text is read as the one the environment names for
/// it.
pub proof fn lemma_open_zone(w: World, why: Unknown)
    requires
        why.name() == open_name("time_zone"@),
    ensures
        reads_as(
            w,
            open_json(why, formal::Json::Str("any"@)),
            taken(w.env, means::Choice::Open(Open::<Text> { id: why.name(), candidates: None })),
        ),
{
    letters!["open" "id" "reason" "cql:"];
    let j = open_json(why, formal::Json::Str("any"@));
    let of = j->Object_0;
    lemma_under(of, "open"@, 0);
    lemma_under(of, "id"@, 1);
    lemma_under(of, "reason"@, 2);
    assert forall|c: means::Choice<Text>| form::name_option(j) == Some(c) implies c
        == means::Choice::Open(Open::<Text> { id: why.name(), candidates: None }) by {
        assert(c is Open);
    }
}

/// What a function of one value that is no list is given.
proof fn lemma_alone(v: Value)
    requires
        !(v is List),
    ensures
        ({
            let given = seq![v].map_values(|v: Value| one(v));
            &&& given =~= seq![v]
            &&& some_missing(given) == (v is Missing)
            &&& !some_list(given, 0)
        }),
{
    let given = seq![v].map_values(|v: Value| one(v));
    assert(given[0] == v);
}

/// A call of `date_part` gives what the definition says.
proof fn lemma_part_value(
    e: Env,
    part: DatePart,
    c: means::Choice<Text>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        !(v is List),
    ensures
        call(e, means::Function::DatePart { part, zone: c }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(part_value(v, part, taken(e, c))),
{
    lemma_alone(v);
    reveal(call);
    reveal(function);
}

/// A call of `date_part` of a value, by the zone that its option names.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_worth(
    first: Term,
    dressed: Term,
    r: Term,
    arg: Term,
    part: DatePart,
    zone: formal::Json,
    target: Text,
    w: World,
    s: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("date_part"@, each(seq![arg])),
        put_in(first.formal(), "part"@, part.formal(), dressed.formal()),
        put_in(dressed.formal(), "zone"@, zone, r.formal()),
        reads_as(w, zone, target),
        worth(w, arg, s, v),
        !(v is List),
    ensures
        worth(w, r, s, part_value(v, part, target)),
{
    call_names!();
    let args = each(seq![arg]);
    lemma_calls("date_part"@, args);
    lemma_option(first.formal(), "date_part"@, args, "part"@, part.formal(), dressed.formal());
    lemma_option(dressed.formal(), "date_part"@, args, "zone"@, zone, r.formal());
    part.lemma_reads();
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        part_value(v, part, target),
    ) by {
        let deep = lemma_called(r.formal(), "date_part"@, args, x);
        reveal(form::function_form);
        reveal(form::date_part_form);
        assert(get(r.formal(), "zone"@) == Some(zone));
        assert(get(r.formal(), "part"@) == Some(part.formal()));
        assert(form::word_of::<DatePart>(part.formal()) == Some(part));
        assert(form::date_part_form(form::readers(deep), r.formal()) is Some);
        let c = form::name_option(zone)->0;
        let f = means::Function::DatePart { part, zone: c };
        assert(x->Call_0 == f);
        let values = seq![v];
        lemma_arguments_give(w, seq![arg], x->Call_1, s, values);
        assert forall|here: Scope| #[trigger] alike(here, s) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Ok::<Value, Stop>(part_value(v, part, target)) by {
            lemma_part_value(w.env, part, c, v, inner_of(w, f, here));
        }
        lemma_call_gives(w, f, x->Call_1, s, values, part_value(v, part, target));
    }
}

/// The run's time.
pub proof fn lemma_now_worth(w: World, now: Term, s: Scope)
    requires
        forall|x: means::Term| #[trigger] says_term(now.formal(), x) ==> x == means::Term::Now,
    ensures
        worth(w, now, s, Value::Time(w.run.now)),
{
    assert forall|x: means::Term| #[trigger] says_term(now.formal(), x) implies gives(
        w,
        x,
        s,
        Value::Time(w.run.now),
    ) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
}

/// The start or the end of the window of the run, a time where the run has one.
pub proof fn lemma_edge_worth(w: World, edge: Term, start: bool, s: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(edge.formal(), x) ==> x == (if start {
                means::Term::Start
            } else {
                means::Term::End
            }),
    ensures
        worth(
            w,
            edge,
            s,
            time_or_missing(
                if start {
                    w.run.start
                } else {
                    w.run.end
                },
            ),
        ),
{
    assert forall|x: means::Term| #[trigger] says_term(edge.formal(), x) implies gives(
        w,
        x,
        s,
        time_or_missing(
            if start {
                w.run.start
            } else {
                w.run.end
            },
        ),
    ) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
}

/// The milliseconds of a window's end that the run does not have are none.
pub proof fn lemma_window(at: Option<int>)
    ensures
        millis(time_or_missing(at)) == window_value(at),
{
}

/// A value as a whole number of milliseconds, as a time of the module.
pub proof fn lemma_nanos(v: Value)
    requires
        !(v is List) && !(v is Map) && !(v is Bool),
    ensures
        cast(
            cast(v, Kind::Int, None, Fraction::Missing),
            Kind::Time,
            Some(1_000_000int),
            Fraction::Cut,
        ) == nanos_of(v),
{
    reveal(super::super::meaning::counted);
    reveal(number::int_value);
}

} // verus!
