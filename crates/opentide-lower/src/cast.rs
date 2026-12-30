//! Casts that any language can use: a value as a number, a text or a time, and
//! the whole units of a time or a duration. SPL's and CQL's translations do.
//!
//! What is proved: each has the value that `opentide_semantics::number::cast`
//! gives, for every value, wherever it stands. What has none is `missing`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFail;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again, made_call,
    of_calls,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each, plainly, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Fraction, Kind};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `cast` to a type, with the length that a number is counted in.
pub open spec fn casts(to: Kind, unit: Option<int>) -> means::Function {
    casting(to, unit, Fraction::Cut)
}

/// `cast` with what becomes of a fraction.
pub open spec fn casting(to: Kind, unit: Option<int>, how: Fraction) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit,
        fraction: means::Choice::Set(how),
    }
}

/// What a value is as another type; a fraction is cut off a whole number.
pub open spec fn as_kind(v: Value, to: Kind, unit: Option<int>) -> Value {
    cast(v, to, unit, Fraction::Cut)
}

/// A call of `cast` gives that.
proof fn lemma_cast(
    e: Env,
    to: Kind,
    unit: Option<int>,
    how: Fraction,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        !(to is List),
    ensures
        call(e, casting(to, unit, how), seq![v], false, inner) == Ok::<Value, Stop>(
            number::cast(v, to, unit, how),
        ),
{
    reveal(call);
    reveal(function);
    lemma_one_again(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
    assert(some_missing(own) <==> one(v) is Missing);
    assert(some_list(own, 0) <==> one(v) is List);
}

/// What is read of a `cast` with its options.
proof fn lemma_read(
    j: formal::Json,
    args: formal::Json,
    to: Kind,
    unit: Option<i64>,
    how: Fraction,
    deep: nat,
    f: means::Function,
)
    requires
        calls(j, "cast"@, args),
        get(j, "to"@) == Some(to.formal()),
        get(j, "on_fail"@) is None,
        get(j, "fraction"@) == Some(how.formal()) || (get(j, "fraction"@) is None && how is Cut),
        get(j, "unit"@) == match unit {
            Some(n) => Some(Duration(n).formal()),
            None => None::<formal::Json>,
        },
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f == casting(
            to,
            match unit {
                Some(n) => Some(n as int),
                None => None,
            },
            how,
        ),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast"];
    to.lemma_reads();
    how.lemma_reads();
    reveal(form::function_form);
    reveal(form::cast_form);
    if let Some(n) = unit {
        crate::clock::lemma_length(n as int);
        reveal(form::a_duration);
        assert(form::a_duration(Duration(n).formal()) == Some(n as int));
    }
    assert(form::word_of::<Kind>(to.formal()) == Some(to));
}

/// Such a draft is that call.
proof fn lemma_made(
    bare: Term,
    typed: Term,
    sized: Term,
    r: Term,
    args: Seq<Term>,
    to: Kind,
    unit: Option<i64>,
    how: Option<Fraction>,
)
    requires
        bare.formal() == crate::made::call_json("cast"@, each(args)),
        put_in(bare.formal(), "to"@, to.formal(), typed.formal()),
        match unit {
            Some(n) => put_in(typed.formal(), "unit"@, Duration(n).formal(), sized.formal()),
            None => sized == typed,
        },
        match how {
            Some(how) => put_in(sized.formal(), "fraction"@, how.formal(), r.formal()),
            None => r == sized,
        },
    ensures
        plainly(r.formal()),
        made_call(
            r,
            casting(
                to,
                match unit {
                    Some(n) => Some(n as int),
                    None => None,
                },
                match how {
                    Some(how) => how,
                    None => Fraction::Cut,
                },
            ),
            args,
        ),
{
    letters!["call" "args" "lists" "field" "const" "row" "to" "unit" "on_fail" "fraction"];
    lemma_calls("cast"@, each(args));
    assert(calls(typed.formal(), "cast"@, each(args)));
    assert(calls(sized.formal(), "cast"@, each(args)));
    assert(calls(r.formal(), "cast"@, each(args)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == casting(
        to,
        match unit {
            Some(n) => Some(n as int),
            None => None,
        },
        match how {
            Some(how) => how,
            None => Fraction::Cut,
        },
    ) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "cast"@, each(args), x);
        let read = match how {
            Some(how) => how,
            None => Fraction::Cut,
        };
        lemma_read(r.formal(), each(args), to, unit, read, deep, x->Call_0);
    }
}

} // verus!

/// A value as another type, a time or a duration counted in `unit`; `missing`
/// where it is none.
#[verus_spec(r =>
    requires
        !(to is List),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, to, match unit { Some(n) => Some(n.0 as int), None => None })),
)]
pub fn as_a(of: Term, to: Kind, unit: Option<Duration>) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("cast", args);
    proof_decl! { let ghost first = bare; }
    let typed = bare.with("to", to);
    proof_decl! { let ghost second = typed; }
    proof_decl! { let ghost per = match unit { Some(n) => Some(n.0), None => None }; }
    let r = match unit {
        Some(unit) => typed.with("unit", unit),
        None => typed,
    };
    proof! {
        lemma_made(first, second, r, r, given, to, per, None);
        let per = match per { Some(n) => Some(n as int), None => None };
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, as_kind(v, to, per)) by {
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, casts(to, per), values, false, inner) == Ok::<Value, Stop>(as_kind(v, to, per)) by {
                lemma_cast(w.env, to, per, Fraction::Cut, v, inner);
            }
            assert(comes_out(w.env, casts(to, per), values, as_kind(v, to, per)));
            lemma_call_worth(w, r, casts(to, per), given, at, values, as_kind(v, to, per));
        }
    }
    r
}

/// How many whole units a time or a duration has, and what becomes of a fraction.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, Kind::Int, Some(unit.0 as int), how)),
)]
pub fn count(of: Term, unit: Duration, how: Fraction) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("cast", args);
    proof_decl! { let ghost first = bare; }
    let typed = bare.with("to", Kind::Int);
    proof_decl! { let ghost second = typed; }
    let sized = typed.with("unit", unit);
    proof_decl! { let ghost third = sized; }
    let r = sized.with("fraction", how);
    proof! {
        let per = unit.0 as int;
        lemma_made(first, second, third, r, given, Kind::Int, Some(unit.0), Some(how));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, number::cast(v, Kind::Int, Some(per), how)) by {
            let f = casting(Kind::Int, Some(per), how);
            let u = number::cast(v, Kind::Int, Some(per), how);
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_cast(w.env, Kind::Int, Some(per), how, v, inner);
            }
            assert(comes_out(w.env, f, values, u));
            lemma_call_worth(w, r, f, given, at, values, u);
        }
    }
    r
}

/// A number that has no fraction, as a whole number; `missing` for a fraction, for what is no
/// number and for a time or a duration, which no unit says how to count.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, Kind::Int, None, Fraction::Missing)),
)]
pub fn whole_number(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("cast", args);
    proof_decl! { let ghost first = bare; }
    let typed = bare.with("to", Kind::Int);
    proof_decl! { let ghost second = typed; }
    let r = typed.with("fraction", Fraction::Missing);
    proof! {
        lemma_made(first, second, second, r, given, Kind::Int, None, Some(Fraction::Missing));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, number::cast(v, Kind::Int, None, Fraction::Missing)) by {
            let f = casting(Kind::Int, None, Fraction::Missing);
            let u = number::cast(v, Kind::Int, None, Fraction::Missing);
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_cast(w.env, Kind::Int, None, Fraction::Missing, v, inner);
            }
            assert(comes_out(w.env, f, values, u));
            lemma_call_worth(w, r, f, given, at, values, u);
        }
    }
    r
}

/// The time so many seconds since the epoch are.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Time, Some(1_000_000_000int))),
)]
pub fn moment(of: Term) -> Term {
    as_a(of, Kind::Time, Some(Duration(1_000_000_000)))
}

/// The seconds since the epoch that a time is, with a fraction.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Real, Some(1_000_000_000int))),
)]
pub fn seconds(of: Term) -> Term {
    as_a(of, Kind::Real, Some(Duration(1_000_000_000)))
}

/// A number, or nothing.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Real, None)),
)]
pub fn number(of: Term) -> Term {
    as_a(of, Kind::Real, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{Constant, Op, Predicate};
    use crate::words::Truth;
    use opentide_mir::{Environment, Event, Json, Kind as Is, Trace, evaluate, read};

    /// The options of a cast, each with its text.
    fn options(of: &Term) -> Vec<(&str, &str)> {
        let Is::Object(all) = &of.draft().kind else {
            return Vec::new();
        };
        all.iter()
            .filter_map(|(key, value)| match &value.kind {
                Is::Str(text) => Some((key.as_str(), text.as_str())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_cast_writes_its_options() {
        let field = || Term::field("a", None);
        let to_real = [("call", "cast"), ("to", "real")];
        assert_eq!(options(&number(field())), to_real);
        assert_eq!(
            options(&seconds(field())),
            [to_real[0], to_real[1], ("unit", "1s")]
        );
        assert_eq!(
            options(&moment(field())),
            [to_real[0], ("to", "time"), ("unit", "1s")]
        );
        assert_eq!(
            options(&as_a(field(), Kind::Str, None)),
            [to_real[0], ("to", "string")]
        );
    }

    #[test]
    fn a_count_says_its_options_in_order() {
        let made = count(Term::field("a", None), Duration(1_000_000), Fraction::Cut);
        assert_eq!(
            options(&made),
            [
                ("call", "cast"),
                ("to", "int"),
                ("unit", "1ms"),
                ("fraction", "cut")
            ]
        );
    }

    /// A draft as the text of a module.
    fn json(of: &Json) -> String {
        match &of.kind {
            Is::Object(all) => {
                let one = |(k, v): &(String, Json)| format!("{k:?}:{}", json(v));
                format!("{{{}}}", all.iter().map(one).collect::<Vec<_>>().join(","))
            }
            Is::List(all) => format!("[{}]", all.iter().map(json).collect::<Vec<_>>().join(",")),
            Is::Str(of) => format!("{of:?}"),
            Is::Int(n) => n.to_string(),
            Is::Bool(is) => is.to_string(),
            _ => "null".to_owned(),
        }
    }

    /// Whether the evaluator finds a term, of an event with no fields, equal to a
    /// constant.
    fn gives(term: Term, want: Constant) -> bool {
        let want = Term::constant(want);
        let test = Predicate::test(term, Op::Eq(None), vec![want], Truth::False);
        let module = format!(
            r#"{{"mir":"1.0","language":"test","profile":"test/1","alert":null,"plans":{{"main":
            {{"node":"filter","input":{{"node":"source","name":"events"}},"where":{}}}}}}}"#,
            json(test.draft())
        );
        let module = read(&module).unwrap();
        let event = Event {
            id: "e".to_owned(),
            source: "events".to_owned(),
            time: 0,
            arrived: 0,
            fields: Vec::new(),
        };
        let trace = Trace {
            times: vec![1],
            events: vec![event],
        };
        let given = Environment {
            references: Vec::new(),
            boxes: Vec::new(),
            open: Vec::new(),
            pick: None,
            exact: true,
            budget: None,
        };
        let alerts = evaluate(&module, &trace, &given).map_err(|_| "no answer");
        alerts.unwrap().iter().any(|alert| !alert.rows.is_empty())
    }

    /// The time so many thousandths of a second since the epoch are.
    fn at(millis: i64) -> Term {
        let of = Term::constant(Constant::Int(millis));
        as_a(of, Kind::Time, Some(Duration(1_000_000)))
    }

    #[test]
    fn the_evaluator_does_what_is_said_of_a_fraction() {
        let by = |how| count(at(-1500), Duration(1_000_000_000), how);
        assert!(gives(by(Fraction::Cut), Constant::Int(-1)));
        assert!(gives(by(Fraction::Floor), Constant::Int(-2)));
        assert!(gives(by(Fraction::Round), Constant::Int(-2)));
        assert!(!gives(by(Fraction::Missing), Constant::Int(-1)));
        assert!(!gives(by(Fraction::Missing), Constant::Int(-2)));
    }

    #[test]
    fn the_evaluator_counts_the_units_of_a_time() {
        let millis = count(at(1500), Duration(1_000_000), Fraction::Cut);
        assert!(gives(millis, Constant::Int(1500)));
        let whole = count(
            moment(Term::constant(Constant::Int(2))),
            Duration(1_000_000),
            Fraction::Missing,
        );
        assert!(gives(whole, Constant::Int(2000)));
    }
}
