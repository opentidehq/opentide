//! Calls of `cast`, which every language shares: a value as another type, the
//! whole steps of a time or a duration, and the time a number of steps is.
//!
//! What is proved: each call has the value that the definition's `cast` gives
//! with these options, for every value of its argument, wherever it stands.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, duration_text, in_units, int_text, units};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFail;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again, lemma_option,
    lemma_plain_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Fraction, Kind};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of a `cast`, and of the functions that are read before it.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "call" "args" "lists" "field" "const" "row" "to" "on_fail" "unit" "fraction"] };
}

/// How much one step of a count is.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Per {
    /// A second.
    Second,
    /// A thousandth of a second.
    Millisecond,
}

verus! {

impl Per {
    /// How long one step is.
    pub open spec fn nanoseconds(self) -> int {
        match self {
            Per::Second => 1_000_000_000,
            Per::Millisecond => 1_000_000,
        }
    }

    /// The duration that a module writes for one step.
    pub open spec fn word(self) -> Seq<char> {
        match self {
            Per::Second => "1s"@,
            Per::Millisecond => "1ms"@,
        }
    }
}

/// The duration that is written for a step is read back as its length.
proof fn lemma_step(per: Per)
    ensures
        form::a_duration(formal::Json::Str(per.word())) == Some(per.nanoseconds()),
{
    letters!["1s" "1ms" "s" "ms"];
    lemma_length(per.nanoseconds());
    reveal_with_fuel(in_units, 8);
    reveal_with_fuel(decimal, 2);
    assert(units().len() == 7);
    assert(units()[0].1 == 86_400_000_000_000int) by (compute);
    assert(units()[1].1 == 3_600_000_000_000int) by (compute);
    assert(units()[2].1 == 60_000_000_000int) by (compute);
    assert(units()[3].1 == 1_000_000_000int) by (compute);
    assert(units()[4].1 == 1_000_000int) by (compute);
    assert(units()[5].1 == 1_000int) by (compute);
    assert(units()[6].1 == 1int) by (compute);
    assert(int_text(1) =~= seq!['1']);
    assert(in_units(0, 7) =~= Seq::empty());
    assert(in_units(0, 6) =~= Seq::empty());
    assert(in_units(0, 5) =~= Seq::empty());
    assert(in_units(0, 4) =~= Seq::empty());
    match per {
        Per::Second => {
            assert(in_units(1_000_000_000, 3) =~= "1s"@);
            assert(in_units(1_000_000_000, 2) =~= "1s"@);
            assert(in_units(1_000_000_000, 1) =~= "1s"@);
            assert(in_units(1_000_000_000, 0) =~= "1s"@);
        },
        Per::Millisecond => {
            assert(in_units(1_000_000, 4) =~= "1ms"@);
            assert(in_units(1_000_000, 3) =~= "1ms"@);
            assert(in_units(1_000_000, 2) =~= "1ms"@);
            assert(in_units(1_000_000, 1) =~= "1ms"@);
            assert(in_units(1_000_000, 0) =~= "1ms"@);
        },
    }
    assert(duration_text(per.nanoseconds()) =~= per.word());
    reveal(form::a_duration);
}

/// `cast` with these options, which gives `missing` where it fails.
pub open spec fn casting(to: Kind, unit: Option<int>, how: Fraction) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit,
        fraction: means::Choice::Set(how),
    }
}

/// The length of one step, where a count has one.
pub open spec fn length_of(per: Option<Per>) -> Option<int> {
    match per {
        Some(per) => Some(per.nanoseconds()),
        None => None,
    }
}

/// What the function gives of a value.
proof fn lemma_casting(
    e: Env,
    to: Kind,
    unit: Option<int>,
    how: Fraction,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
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
    if one(v) is Missing {
        assert(some_missing(own));
    }
    if v is Missing {
        assert(some_missing(seq![v]));
    }
}

/// A call of `cast` with these keys is read as that function.
proof fn lemma_cast_read(r: Term, of: Term, to: Kind, per: Option<Per>, how: Fraction)
    requires
        calls(r.formal(), "cast"@, each(seq![of])),
        get(r.formal(), "to"@) == Some(to.formal()),
        get(r.formal(), "on_fail"@) is None,
        get(r.formal(), "unit"@) == (match per {
            Some(per) => Some(formal::Json::Str(per.word())),
            None => None,
        }),
        get(r.formal(), "fraction"@) == Some(how.formal()) || (get(r.formal(), "fraction"@) is None
            && how is Cut),
    ensures
        made_call(r, casting(to, length_of(per), how), seq![of]),
{
    names!();
    to.lemma_reads();
    how.lemma_reads();
    if let Some(per) = per {
        lemma_step(per);
    }
    let args = each(seq![of]);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == casting(to, length_of(per), how) && terms_say(
        args,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "cast"@, args, x);
        reveal(form::function_form);
        reveal(form::cast_form);
    }
}

/// A term that is read so has the value of its argument, made the other type.
proof fn lemma_cast_worth(r: Term, of: Term, to: Kind, unit: Option<int>, how: Fraction)
    requires
        made_call(r, casting(to, unit, how), seq![of]),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, to, unit, how)),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(
        w,
        r,
        at,
        number::cast(v, to, unit, how),
    ) by {
        let f = casting(to, unit, how);
        let u = number::cast(v, to, unit, how);
        let values = seq![v];
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(u) by {
            lemma_casting(w.env, to, unit, how, v, inner);
        }
        lemma_call_worth(w, r, f, seq![of], at, values, u);
    }
}

} // verus!

#[verus_verify]
impl Per {
    /// One step, as a module writes it.
    #[verus_spec(r => ensures r@ == self.word())]
    fn written(self) -> &'static str {
        match self {
            Self::Second => "1s",
            Self::Millisecond => "1ms",
        }
    }
}

/// A value as a text, a number or a bool; `missing` where it is none.
#[must_use]
#[verus_spec(r =>
    requires
        to is Str || to is Int || to is Real || to is Bool,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, to, None, Fraction::Cut)),
)]
pub fn cast(of: Term, to: Kind) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("cast", args);
    proof_decl! { let ghost called = first; }
    let r = first.with("to", to);
    proof! {
        names!();
        let args = each(seq![of]);
        lemma_calls("cast"@, args);
        lemma_option(called.formal(), "cast"@, args, "to"@, to.formal(), r.formal());
        lemma_plain_option(called.formal(), "cast"@, args, "to"@, to.formal(), r.formal());
        lemma_cast_read(r, of, to, None, Fraction::Cut);
        lemma_cast_worth(r, of, to, None, Fraction::Cut);
    }
    r
}

/// A value as a whole number, and what becomes of a fraction.
#[must_use]
#[verus_spec(r =>
    requires
        to is Int,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, to, None, how)),
)]
pub fn cast_by(of: Term, to: Kind, how: Fraction) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("cast", args);
    proof_decl! { let ghost called = first; }
    let typed = first.with("to", to);
    proof_decl! { let ghost second = typed; }
    let r = typed.with("fraction", how);
    proof! {
        names!();
        let args = each(seq![of]);
        lemma_calls("cast"@, args);
        lemma_option(called.formal(), "cast"@, args, "to"@, to.formal(), second.formal());
        lemma_option(second.formal(), "cast"@, args, "fraction"@, how.formal(), r.formal());
        assert(get(second.formal(), "row"@) is None);
        lemma_plain_option(second.formal(), "cast"@, args, "fraction"@, how.formal(), r.formal());
        lemma_cast_read(r, of, to, None, how);
        lemma_cast_worth(r, of, to, None, how);
    }
    r
}

/// How many whole steps a time or a duration has.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, Kind::Int, Some(per.nanoseconds()), how)),
)]
pub fn count(of: Term, per: Per, how: Fraction) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("cast", args);
    proof_decl! { let ghost called = first; }
    let typed = first.with("to", Kind::Int);
    proof_decl! { let ghost second = typed; }
    let stepped = typed.with("unit", per.written());
    proof_decl! { let ghost third = stepped; }
    let r = stepped.with("fraction", how);
    proof! {
        names!();
        let args = each(seq![of]);
        let step = formal::Json::Str(per.word());
        lemma_calls("cast"@, args);
        lemma_option(called.formal(), "cast"@, args, "to"@, Kind::Int.formal(), second.formal());
        lemma_option(second.formal(), "cast"@, args, "unit"@, step, third.formal());
        lemma_option(third.formal(), "cast"@, args, "fraction"@, how.formal(), r.formal());
        assert(get(third.formal(), "row"@) is None);
        lemma_plain_option(third.formal(), "cast"@, args, "fraction"@, how.formal(), r.formal());
        lemma_cast_read(r, of, Kind::Int, Some(per), how);
        lemma_cast_worth(r, of, Kind::Int, Some(per.nanoseconds()), how);
    }
    r
}

/// The time that a number of steps is, counted from the epoch. A time stays as
/// it is, and a text is read as a time.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, number::cast(v, Kind::Time, Some(per.nanoseconds()), Fraction::Cut)),
)]
pub fn time_of(of: Term, per: Per) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("cast", args);
    proof_decl! { let ghost called = first; }
    let typed = first.with("to", Kind::Time);
    proof_decl! { let ghost second = typed; }
    let r = typed.with("unit", per.written());
    proof! {
        names!();
        let args = each(seq![of]);
        let step = formal::Json::Str(per.word());
        lemma_calls("cast"@, args);
        lemma_option(called.formal(), "cast"@, args, "to"@, Kind::Time.formal(), second.formal());
        lemma_option(second.formal(), "cast"@, args, "unit"@, step, r.formal());
        assert(get(second.formal(), "row"@) is None);
        lemma_plain_option(second.formal(), "cast"@, args, "unit"@, step, r.formal());
        lemma_cast_read(r, of, Kind::Time, Some(per), Fraction::Cut);
        lemma_cast_worth(r, of, Kind::Time, Some(per.nanoseconds()), Fraction::Cut);
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{Constant, Op, Predicate};
    use crate::words::Truth;
    use opentide_mir::{Environment, Event, Json, Kind as Is, Trace, evaluate, read};

    /// A draft as a text, its keys in their order.
    fn text(of: &Json) -> String {
        match &of.kind {
            Is::Object(all) => {
                let one = |(k, v): &(String, Json)| format!("{k:?}:{}", text(v));
                format!("{{{}}}", all.iter().map(one).collect::<Vec<_>>().join(","))
            }
            Is::List(all) => format!("[{}]", all.iter().map(text).collect::<Vec<_>>().join(",")),
            Is::Str(of) => format!("{of:?}"),
            Is::Int(n) => n.to_string(),
            Is::Bool(is) => is.to_string(),
            _ => "null".to_owned(),
        }
    }

    fn a() -> Term {
        Term::field("a", None)
    }

    #[test]
    fn a_cast_says_its_options_in_order() {
        let made = |of: &Term| text(of.draft());
        let of_a = r#""call":"cast","args":[{"field":"a"}]"#;
        assert_eq!(
            made(&cast(a(), Kind::Str)),
            format!(r#"{{{of_a},"to":"string"}}"#)
        );
        assert_eq!(
            made(&cast_by(a(), Kind::Int, Fraction::Floor)),
            format!(r#"{{{of_a},"to":"int","fraction":"floor"}}"#)
        );
        assert_eq!(
            made(&count(a(), Per::Millisecond, Fraction::Cut)),
            format!(r#"{{{of_a},"to":"int","unit":"1ms","fraction":"cut"}}"#)
        );
        assert_eq!(
            made(&time_of(a(), Per::Second)),
            format!(r#"{{{of_a},"to":"time","unit":"1s"}}"#)
        );
    }

    /// Whether the evaluator finds a term, of an event with no fields, equal to a
    /// constant.
    fn gives(term: Term, want: Constant) -> bool {
        let want = Term::constant(want);
        let test = Predicate::test(term, Op::Eq(None), vec![want], Truth::False);
        let module = format!(
            r#"{{"mir":"1.0","language":"test","profile":"test/1","alert":null,"plans":{{"main":
            {{"node":"filter","input":{{"node":"source","name":"events"}},"where":{}}}}}}}"#,
            text(test.draft())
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

    fn word(of: &str) -> Term {
        Term::text(of)
    }

    fn int(of: i64) -> Constant {
        Constant::Int(of)
    }

    #[test]
    fn the_evaluator_casts_to_each_type() {
        assert!(gives(cast(word("12"), Kind::Int), int(12)));
        assert!(gives(cast(word("TRUE"), Kind::Bool), Constant::Bool(true)));
        assert!(gives(
            cast(Term::constant(int(12)), Kind::Str),
            Constant::Text("12".to_owned())
        ));
        assert!(gives(cast(cast(word("3"), Kind::Real), Kind::Int), int(3)));
    }

    #[test]
    fn the_evaluator_does_what_is_said_of_a_fraction() {
        let by = |how| cast_by(word("-1.5"), Kind::Int, how);
        assert!(gives(by(Fraction::Cut), int(-1)));
        assert!(gives(by(Fraction::Floor), int(-2)));
        assert!(gives(by(Fraction::Round), int(-2)));
        assert!(!gives(by(Fraction::Missing), int(-1)));
        assert!(!gives(by(Fraction::Missing), int(-2)));
    }

    #[test]
    fn the_evaluator_counts_the_steps_of_a_time() {
        let at = || time_of(Term::constant(int(1500)), Per::Millisecond);
        assert!(gives(
            count(at(), Per::Millisecond, Fraction::Cut),
            int(1500)
        ));
        assert!(gives(count(at(), Per::Second, Fraction::Floor), int(1)));
        assert!(gives(count(at(), Per::Second, Fraction::Round), int(2)));
        let at = time_of(Term::constant(int(2)), Per::Second);
        assert!(gives(
            count(at, Per::Millisecond, Fraction::Missing),
            int(2000)
        ));
    }
}
