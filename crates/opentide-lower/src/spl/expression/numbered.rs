//! The module's functions of numbers as terms, each with what it gives: `abs`, `floor`,
//! `ceil`, the logarithms, the angles, and Splunk's `round`, whose steps are doubles.
#[cfg(verus_keep_ghost)]
use super::doubles::{lemma_same_double, lemma_same_nearest};
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again, lemma_option,
    made_call,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::number as to_double;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, int};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, put_in, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{ceiling_of, double_of, floor_of, rounded_count};
use crate::spl::table::whole;
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, work};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{bits, call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, RealFunction, absolute, arithmetic, clocked, divide, fraction, int_value, nearest,
    number, real_call, real_value, ten_to,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, scaled, two_to};
use vstd::prelude::*;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// Every name of a function in a module, up to the last that is asked for here.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of"] };
}

/// A function of one number, or of two, that has no option.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Of {
    /// Without its sign.
    Size,
    /// Rounded down.
    Down,
    /// Rounded up.
    Up,
    /// The square root.
    Root,
    /// The natural logarithm.
    Natural,
    /// The angles.
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
}

verus! {

impl Of {
    /// Its name in a module.
    pub(super) open spec fn name(self) -> Text {
        match self {
            Of::Size => "abs"@,
            Of::Down => "floor"@,
            Of::Up => "ceil"@,
            Of::Root => "sqrt"@,
            Of::Natural => "log"@,
            Of::Sin => "sin"@,
            Of::Cos => "cos"@,
            Of::Tan => "tan"@,
            Of::Asin => "asin"@,
            Of::Acos => "acos"@,
            Of::Atan => "atan"@,
        }
    }

    /// The function it is.
    pub(super) open spec fn function(self) -> means::Function {
        match self {
            Of::Size => means::Function::Abs,
            Of::Down => means::Function::Floor,
            Of::Up => means::Function::Ceil,
            Of::Root => means::Function::Sqrt,
            Of::Natural => means::Function::Log { base: None },
            Of::Sin => means::Function::Sin,
            Of::Cos => means::Function::Cos,
            Of::Tan => means::Function::Tan,
            Of::Asin => means::Function::Asin,
            Of::Acos => means::Function::Acos,
            Of::Atan => means::Function::Atan,
        }
    }

    /// The function of doubles it is.
    pub(super) open spec fn real(self) -> RealFunction {
        match self {
            Of::Root => RealFunction::Sqrt,
            Of::Natural => RealFunction::Ln,
            Of::Sin => RealFunction::Sin,
            Of::Cos => RealFunction::Cos,
            Of::Tan => RealFunction::Tan,
            Of::Asin => RealFunction::Asin,
            Of::Acos => RealFunction::Acos,
            _ => RealFunction::Atan,
        }
    }

    /// What it gives of a value that is read as a number.
    pub(super) open spec fn gives(self, v: Value) -> Value {
        match number(v) {
            None => Value::Missing,
            Some(x) => match self {
                Of::Size => absolute(x),
                Of::Down => floor_of(x),
                Of::Up => ceiling_of(x),
                _ => real_call(self.real(), x, x),
            },
        }
    }
}

/// A function without options is read as it.
#[verifier::spinoff_prover]
proof fn lemma_read(of: Of, args: formal::Json, f: means::Function)
    requires
        says_function(call_json(of.name(), args), f),
    ensures
        f == of.function(),
{
    names!();
    letters!["base" "call" "args" "lists" "field" "const"];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::log_form);
    lemma_calls(of.name(), args);
}

/// A number is read from the one value that a value is.
pub(super) proof fn lemma_number_of_one(v: Value)
    ensures
        number(one(v)) == number(v),
        number(v) matches Some(x) ==> number(x) == Some(x) && one(x) == x && (x is Int
            || x is Real),
{
    lemma_one_again(v);
}

/// What it gives, wherever it stands.
#[verifier::spinoff_prover]
proof fn lemma_gives(e: Env, of: Of, v: Value)
    requires
        !clocked(one(v)),
    ensures
        comes_out(e, of.function(), seq![v], of.gives(v)),
{
    hide(absolute);
    hide(fraction);
    hide(floor_of);
    hide(ceiling_of);
    lemma_number_of_one(v);
    let args = seq![v].map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, of.function(), seq![v], false, inner) == Ok::<Value, Stop>(of.gives(v)) by {
        reveal(call);
        assert(args[0] == one(v));
        lemma_one_again(v);
        if one(v) is Missing {
            assert(args[0] is Missing);
            assert(some_missing(args));
        } else if one(v) is List {
            assert(args[0] is List);
            assert(some_list(args, 0));
        } else {
            lemma_function(e, of, one(v), inner);
        }
    }
}

/// The function's own value, of one value.
#[verifier::spinoff_prover]
proof fn lemma_function(e: Env, of: Of, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        one(v) == v,
        !(v is Missing),
        !(v is List),
        !clocked(v),
    ensures
        function(e, of.function(), seq![v], inner) == Ok::<Value, Stop>(of.gives(v)),
{
    lemma_number_of_one(v);
    reveal(function);
}

} // verus!

/// A function of one number as a term.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) && !clocked(one(v)) ==> worth(w, r, at, of.gives(v)),
)]
pub(super) fn of_one(of: Of, x: Term) -> Term {
    let args = vec![x];
    proof_decl! { let ghost given = args@; }
    let r = Term::call(
        match of {
            Of::Size => "abs",
            Of::Down => "floor",
            Of::Up => "ceil",
            Of::Root => "sqrt",
            Of::Natural => "log",
            Of::Sin => "sin",
            Of::Cos => "cos",
            Of::Tan => "tan",
            Of::Asin => "asin",
            Of::Acos => "acos",
            Of::Atan => "atan",
        },
        args,
    );
    proof! {
        let f = of.function();
        assert(made_call(r, f, given)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(given), xs)) by {
                lemma_read(of, each(given), x->Call_0);
            }
        }
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) && !clocked(one(v)) implies worth(w, r, at, of.gives(v)) by {
            lemma_gives(w.env, of, v);
            lemma_call_worth(w, r, f, given, at, seq![v], of.gives(v));
        }
    }
    r
}

verus! {

/// `log` with its base is read as it.
#[verifier::spinoff_prover]
proof fn lemma_log_made(first: Term, r: Term, args: Seq<Term>, base: int)
    requires
        first.formal() == call_json("log"@, each(args)),
        put_in(first.formal(), "base"@, formal::Json::Int(base), r.formal()),
    ensures
        made_call(r, means::Function::Log { base: Some(Value::Int(base)) }, args),
        plainly(r.formal()),
{
    letters!["base" "call" "args" "lists" "field" "const" "row" "log"];
    let j = r.formal();
    lemma_calls("log"@, each(args));
    lemma_option(first.formal(), "log"@, each(args), "base"@, formal::Json::Int(base), j);
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies (x matches means::Term::Call(
        g,
        xs,
        false,
    ) && g == (means::Function::Log { base: Some(Value::Int(base)) }) && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(j, "log"@, each(args), x);
        lemma_log_read(j, each(args), deep, x->Call_0, base);
    }
}

/// The function that such a draft names.
#[verifier::spinoff_prover]
proof fn lemma_log_read(
    j: formal::Json,
    args: formal::Json,
    deep: nat,
    f: means::Function,
    base: int,
)
    requires
        calls(j, "log"@, args),
        get(j, "base"@) == Some(formal::Json::Int(base)),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f == (means::Function::Log { base: Some(Value::Int(base)) }),
{
    names!();
    reveal(form::function_form);
    reveal(form::log_form);
}

/// The logarithm to a base.
pub(super) open spec fn log_to(v: Value, base: int) -> Value {
    match number(v) {
        Some(x) => real_call(RealFunction::Log, x, Value::Int(base)),
        None => Value::Missing,
    }
}

/// What it gives.
#[verifier::spinoff_prover]
proof fn lemma_log_gives(e: Env, v: Value, base: int)
    ensures
        comes_out(
            e,
            means::Function::Log { base: Some(Value::Int(base)) },
            seq![v],
            log_to(v, base),
        ),
{
    let f = means::Function::Log { base: Some(Value::Int(base)) };
    lemma_number_of_one(v);
    let args = seq![v].map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(log_to(v, base)) by {
        reveal(call);
        assert(args[0] == one(v));
        lemma_one_again(v);
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
        } else {
            reveal(function);
        }
    }
}

} // verus!

/// The logarithm to a base as a term.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) ==> worth(w, r, at, log_to(v, base as int)),
)]
pub(super) fn log_of(x: Term, base: i64) -> Term {
    let args = vec![x];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("log", args);
    proof_decl! { let ghost bare = first; }
    let r = first.with("base", int(base));
    proof! {
        let f = means::Function::Log { base: Some(Value::Int(base as int)) };
        lemma_log_made(bare, r, given, base as int);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) implies worth(w, r, at, log_to(v, base as int)) by {
            lemma_log_gives(w.env, v, base as int);
            lemma_call_worth(w, r, f, given, at, seq![v], log_to(v, base as int));
        }
    }
    r
}

verus! {

/// The angle of a point, y first.
pub(super) open spec fn angle_of(y: Value, x: Value) -> Value {
    real_call(RealFunction::Atan2, y, x)
}

/// `atan2` is read as it.
#[verifier::spinoff_prover]
proof fn lemma_angle_read(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("atan2"@, args), f),
    ensures
        f is Atan2,
{
    names!();
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls("atan2"@, args);
}

/// What it gives.
#[verifier::spinoff_prover]
proof fn lemma_angle_gives(e: Env, a: Value, b: Value)
    ensures
        comes_out(e, means::Function::Atan2, seq![a, b], angle_of(a, b)),
{
    lemma_number_of_one(a);
    lemma_number_of_one(b);
    let given = seq![a, b];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(a), one(b)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Atan2, given, false, inner) == Ok::<Value, Stop>(
            angle_of(a, b),
        ) by {
        reveal(call);
        assert(args[0] == one(a) && args[1] == one(b));
        lemma_one_again(a);
        lemma_one_again(b);
        if some_missing(args) {
        } else if some_list(args, 0) {
        } else {
            reveal(function);
        }
    }
}

} // verus!

/// `atan2` as a term.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, y, x, at, a, b) ==> worth(w, r, at, angle_of(a, b)),
)]
pub(super) fn angle(y: Term, x: Term) -> Term {
    let args = vec![y, x];
    proof_decl! { let ghost given = args@; }
    let r = Term::call("atan2", args);
    proof! {
        assert(given =~= seq![y, x]);
        let f = means::Function::Atan2;
        assert(made_call(r, f, given)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(given), xs)) by {
                lemma_angle_read(each(given), x->Call_0);
            }
        }
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, y, x, at, a, b) implies worth(w, r, at, angle_of(a, b)) by {
            lemma_angle_gives(w.env, a, b);
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, seq![a, b][i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_call_worth(w, r, f, given, at, seq![a, b], angle_of(a, b));
        }
    }
    r
}

verus! {

/// The double of Splunk's `pi()`.
pub(super) spec const PI: u64 = 0x4009_21FB_5443_D6F4u64;

/// 3.14159265358 is that double.
pub(super) proof fn lemma_pi()
    ensures
        real_value(314159265358, 100_000_000_000) == Value::Real(PI),
{
    assert(real_value(314159265358, 100_000_000_000) == Value::Real(PI)) by (compute);
}

/// The half is a double.
proof fn lemma_half()
    ensures
        fraction(Value::Real(0x3FE0_0000_0000_0000u64)) == (
            two_to(1073) as int,
            two_to(1074) as int,
        ),
        two_to(1074) == 2 * two_to(1073),
        two_to(1073) > 0,
{
    let bits = 0x3FE0_0000_0000_0000u64;
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(scaled(bits) == two_to(52) * two_to(1021));
    lemma_two_to_sum(52, 1021);
    opentide_semantics::one_double::lemma_two_grows(1073, 1073);
}

proof fn lemma_two_to_sum(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
    decreases a,
{
    if a == 0 {
        assert(two_to(0) == 1);
        assert(a + b == b);
        assert(1 * two_to(b) == two_to(b));
    } else {
        lemma_two_to_sum((a - 1) as nat, b);
        assert(two_to(a + b) == 2 * two_to((a + b - 1) as nat));
        assert(((a - 1) as nat) + b == a + b - 1);
        let (x, y) = (two_to((a - 1) as nat), two_to(b));
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    }
}

} // verus!

/// Splunk's `pi()` as a term.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, real_value(314159265358, 100_000_000_000)),
)]
pub(super) fn pi() -> Term {
    let of = Constant::Real(double(0x4009_21FB_5443_D6F4));
    let r = Term::constant(of);
    proof! {
        lemma_pi();
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, real_value(314159265358, 100_000_000_000)) by {
            lemma_constant_worth(w, of, r, at);
        }
    }
    r
}

verus! {

// ---- `round`
/// The double 0.5.
spec const HALF: u64 = 0x3FE0_0000_0000_0000u64;

/// What Splunk's `round` gives of a value that is read as a number.
pub(super) open spec fn rounded_value(v: Value, digits: nat) -> Value {
    match number(v) {
        None => Value::Missing,
        Some(x) => match rounded_count(x, digits) {
            None => Value::Missing,
            Some(k) => if digits == 0 {
                int_value(k)
            } else {
                real_value(k, ten_to(digits) as int)
            },
        },
    }
}

/// Whether the whole number that it takes on the way is one of 64 bits.
pub(super) open spec fn is_counted(v: Value, digits: nat) -> bool {
    number(v) matches Some(x) ==> (rounded_count(x, digits) matches Some(k) && fits(k))
}

/// Whether a value is the double that a step of `round` gives.
spec fn is_step(v: Value, of: Option<(int, int)>) -> bool {
    v is Real && of == Some(fraction(v))
}

/// A number as a double.
#[verifier::spinoff_prover]
proof fn lemma_first_step(v: Value, x: Value)
    requires
        number(v) == Some(x),
        !clocked(one(v)) && !(one(v) is Bool),
        double_of(fraction(x).0, fraction(x).1) is Some,
    ensures
        is_step(
            as_kind(v, crate::words::Kind::Real, None),
            double_of(fraction(x).0, fraction(x).1),
        ),
{
    lemma_number_of_one(v);
    if let Value::Real(bits) = x {
        lemma_same_double(bits);
    }
}

/// It times 10 to the power of the digits.
#[verifier::spinoff_prover]
proof fn lemma_times_step(v: Value, by: int)
    requires
        v is Real,
        double_of(fraction(v).0 * by, fraction(v).1) is Some,
    ensures
        is_step(
            arithmetic(Operation::Multiply, v, Value::Int(by)),
            double_of(fraction(v).0 * by, fraction(v).1),
        ),
{
    assert(one(v) == v && one(Value::Int(by)) == Value::Int(by));
    assert(fraction(v).1 * 1 == fraction(v).1);
}

/// A double times 1 is that double.
#[verifier::spinoff_prover]
proof fn lemma_same_step(v: Value)
    requires
        v is Real,
        double_of(fraction(v).0 * 1, fraction(v).1) is Some,
    ensures
        is_step(v, double_of(fraction(v).0 * 1, fraction(v).1)),
{
    lemma_same_double(v->Real_0);
    assert(fraction(v).0 * 1 == fraction(v).0);
}

/// And a half more.
#[verifier::spinoff_prover]
proof fn lemma_half_step(v: Value)
    requires
        v is Real,
        double_of(2 * fraction(v).0 + fraction(v).1, 2 * fraction(v).1) is Some,
    ensures
        is_step(
            arithmetic(Operation::Add, v, Value::Real(HALF)),
            double_of(2 * fraction(v).0 + fraction(v).1, 2 * fraction(v).1),
        ),
{
    let h = Value::Real(HALF);
    assert(one(v) == v && one(h) == h);
    lemma_half();
    let (n, k, m) = (fraction(v).0, two_to(1074) as int, two_to(1073) as int);
    assert(fraction(v).1 == k);
    lemma_same_nearest(2 * n + k, 2 * k, m);
    assert(n * k + 1 * m * k == m * (2 * n + k)) by (nonlinear_arith)
        requires
            k == 2 * m,
    ;
    assert(k * k == m * (2 * k)) by (nonlinear_arith)
        requires
            k == 2 * m,
    ;
}

/// Rounded down, and the point put back.
#[verifier::spinoff_prover]
proof fn lemma_last_steps(v: Value, by: int)
    requires
        v is Real,
        by > 0,
    ensures
        Of::Down.gives(v) == int_value(
            opentide_semantics::number::down(fraction(v).0, fraction(v).1),
        ),
        forall|k: int| #[trigger]
            divide(Value::Int(k), Value::Int(by), opentide_semantics::words::Quotient::Real)
                == real_value(k, by),
{
    assert(one(v) == v);
    assert(number(v) == Some(v));
    assert(Of::Down.gives(v) == floor_of(v));
    assert forall|k: int| #[trigger]
        divide(Value::Int(k), Value::Int(by), opentide_semantics::words::Quotient::Real)
            == real_value(k, by) by {
        assert(one(Value::Int(k)) == Value::Int(k));
        assert(one(Value::Int(by)) == Value::Int(by));
        assert(fraction(Value::Int(by)).0 == by);
    }
}

/// The steps one after the other.
#[verifier::spinoff_prover]
proof fn lemma_steps(v: Value, digits: nat, by: int, first: Value, second: Value, third: Value)
    requires
        !clocked(one(v)) && !(one(v) is Bool),
        is_counted(v, digits),
        by == ten_to(digits),
        by > 0,
        first == as_kind(v, crate::words::Kind::Real, None),
        second == (if digits == 0 {
            first
        } else {
            arithmetic(Operation::Multiply, first, Value::Int(by))
        }),
        third == arithmetic(Operation::Add, second, Value::Real(HALF)),
    ensures
        digits == 0 ==> Of::Down.gives(third) == rounded_value(v, digits),
        digits > 0 ==> divide(
            Of::Down.gives(third),
            Value::Int(by),
            opentide_semantics::words::Quotient::Real,
        ) == rounded_value(v, digits),
{
    hide(nearest);
    hide(fraction);
    hide(divide);
    hide(arithmetic);
    hide(as_kind);
    hide(Of::gives);
    match number(v) {
        None => {
            lemma_no_steps(v, by);
        },
        Some(x) => {
            lemma_first_step(v, x);
            if digits == 0 {
                lemma_same_step(first);
            } else {
                lemma_times_step(first, by);
            }
            lemma_half_step(second);
            lemma_last_steps(third, by);
        },
    }
}

/// Of nothing they make nothing.
proof fn lemma_no_steps(v: Value, by: int)
    requires
        number(v) is None,
        !clocked(one(v)) && !(one(v) is Bool),
    ensures
        as_kind(v, crate::words::Kind::Real, None) is Missing,
        arithmetic(Operation::Multiply, Value::Missing, Value::Int(by)) is Missing,
        arithmetic(Operation::Add, Value::Missing, Value::Real(HALF)) is Missing,
        Of::Down.gives(Value::Missing) is Missing,
        divide(
            Value::Missing,
            Value::Int(by),
            opentide_semantics::words::Quotient::Real,
        ) is Missing,
{
    lemma_number_of_one(v);
}

/// 10 to a greater power is greater.
proof fn lemma_ten_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        1 <= ten_to(a) <= ten_to(b),
    decreases b,
{
    if a < b {
        lemma_ten_grows(a, (b - 1) as nat);
    } else if a > 0 {
        lemma_ten_grows((a - 1) as nat, (a - 1) as nat);
    }
}

} // verus!

/// 10 to the power of a number.
#[verus_spec(r =>
    requires
        n <= 18,
    ensures
        r == ten_to(n as nat),
        r > 0,
)]
fn power_of_ten(n: u32) -> i64 {
    let mut r: i64 = 1;
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= 18,
            r == ten_to(i as nat),
            r > 0,
        decreases n - i,
    ))]
    while i < n {
        proof! {
            assert(ten_to(17) == 100_000_000_000_000_000) by (compute);
            lemma_ten_grows(i as nat, 17);
        }
        r *= 10;
        i += 1;
    }
    r
}

/// Splunk's `round`: `floor(x * 10^digits + 0.5) / 10^digits`, each step a double.
#[verus_spec(r =>
    requires
        digits <= 18,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) && !clocked(one(v)) && !(one(v) is Bool)
            && is_counted(v, digits as nat) ==> worth(w, r, at, rounded_value(v, digits as nat)),
)]
pub(super) fn round_of(x: Term, digits: u32) -> Term {
    let by = power_of_ten(digits);
    let first = to_double(x);
    proof_decl! { let ghost one_ = first; }
    let scale = whole(by);
    proof_decl! { let ghost ten = scale; }
    let second = if digits == 0 {
        first
    } else {
        work(Work::Multiply, first, scale)
    };
    proof_decl! { let ghost two = second; }
    let of = Constant::Real(double(0x3FE0_0000_0000_0000));
    let half = Term::constant(of);
    proof_decl! { let ghost more = half; }
    let third = work(Work::Add, second, half);
    proof_decl! { let ghost three = third; }
    let count = of_one(Of::Down, third);
    proof_decl! { let ghost four = count; }
    let back = whole(by);
    proof_decl! { let ghost least = back; }
    let r = if digits == 0 {
        count
    } else {
        work(Work::Divide, count, back)
    };
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x, at, v) && !clocked(one(v)) && !(one(v) is Bool)
            && is_counted(v, digits as nat) implies worth(w, r, at, rounded_value(v, digits as nat)) by {
            let a = as_kind(v, crate::words::Kind::Real, None);
            let b = if digits == 0 { a } else { arithmetic(Operation::Multiply, a, Value::Int(by as int)) };
            let c = arithmetic(Operation::Add, b, Value::Real(HALF));
            assert(worth(w, one_, at, a));
            assert(digits != 0 ==> two_worth(w, one_, ten, at, a, Value::Int(by as int)));
            assert(worth(w, two, at, b));
            lemma_constant_worth(w, of, more, at);
            assert(two_worth(w, two, more, at, b, Value::Real(HALF)));
            assert(worth(w, three, at, c));
            lemma_unclocked(b, Value::Real(HALF));
            assert(worth(w, four, at, Of::Down.gives(c)));
            assert(digits != 0 ==> two_worth(w, four, least, at, Of::Down.gives(c), Value::Int(by as int)));
            lemma_steps(v, digits as nat, by as int, a, b, c);
        }
    }
    r
}

verus! {

/// A sum with a double is no time.
proof fn lemma_unclocked(a: Value, h: Value)
    requires
        h == Value::Real(HALF),
    ensures
        !clocked(one(arithmetic(Operation::Add, a, h))),
{
    assert(one(h) == h);
}

} // verus!
