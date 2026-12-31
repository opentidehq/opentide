//! The `math:` functions of two numbers: `math:mod()`, `math:pow()` and `math:arctan2()`.
//!
//! What is proved: each is worth what `math_given` says of the call, or the vendor's answer
//! where that says nothing.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use opentide_mir::spelled::{characters, writes_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, reads_lists, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{RealFunction, modulo, number, power, real_call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Whole;
use vstd::prelude::*;

use super::super::given::{Named, field_in};
#[cfg(verus_keep_ghost)]
use super::super::given::{as_field, lemma_argument};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{double, floor_of, math_given, number_or_field, unless_past};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::named_value;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, argument, field, field_named, other, written_number};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_seen, one_string};
use super::super::steps::given;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::made::{lemma_double_is_real, lemma_double_kind};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_called, lemma_calls, made_call};
use crate::cast;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says_term, terms_say};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};

/// The names of functions and options, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        ]
    };
}

verus! {

/// A `math:` function of two numbers.
#[derive(Clone, Copy)]
pub enum Pair {
    /// `math:mod()`.
    Mod,
    /// `math:pow()`.
    Pow,
    /// `math:arctan2()`.
    Atan2,
}

/// The function that a name is.
pub open spec fn pair_of(name: Text) -> Option<Pair> {
    if name == "math:mod"@ {
        Some(Pair::Mod)
    } else if name == "math:pow"@ {
        Some(Pair::Pow)
    } else if name == "math:arctan2"@ {
        Some(Pair::Atan2)
    } else {
        None
    }
}

/// The parameter of the first number that the function of the module takes.
pub open spec fn first_of(of: Pair) -> Text {
    if of is Atan2 {
        "y"@
    } else {
        "field"@
    }
}

/// And of the second.
pub open spec fn second_of(of: Pair) -> Text {
    match of {
        Pair::Mod => "divisor"@,
        Pair::Pow => "exponent"@,
        Pair::Atan2 => "x"@,
    }
}

/// The value of a parameter, which may be written as a number where `written` says so.
#[verifier::opaque]
spec fn input_of(q: Asked, args: Seq<(Text, Arg)>, name: Text, written: bool) -> Option<Value> {
    if written {
        number_or_field(q, args, name)
    } else {
        named_value(q, args, name)
    }
}

/// What a function gives of two doubles.
#[verifier::opaque]
spec fn pair_gives(of: Pair, a: Value, b: Value) -> Value {
    match of {
        Pair::Mod => modulo(floor_of(a), floor_of(b), Whole::Floor),
        Pair::Pow => real_call(RealFunction::Pow, a, b),
        Pair::Atan2 => real_call(RealFunction::Atan2, a, b),
    }
}

/// What a function gives of two values, or nothing where the vendor is asked.
spec fn pair_said(of: Pair, a: Value, b: Value) -> Option<Value> {
    unless_past(seq![double(a), double(b)], pair_gives(of, double(a), double(b)))
}

/// What a function gives of two values, or the vendor's answer.
#[verifier::opaque]
spec fn said_or(of: Pair, a: Value, b: Value, v0: Value) -> Value {
    match pair_said(of, a, b) {
        Some(x) => x,
        None => v0,
    }
}

/// It is the vendor's answer where the two numbers are there and give nothing.
proof fn lemma_said_or(of: Pair, a: Value, b: Value, v0: Value)
    ensures
        said_or(of, a, b, v0) == if there(double(a)) && there(double(b)) && !there(
            pair_gives(of, double(a), double(b)),
        ) {
            v0
        } else {
            pair_gives(of, double(a), double(b))
        },
{
    hide(double);
    reveal(said_or);
    let gives = pair_gives(of, double(a), double(b));
    lemma_pair_one(of, double(a), double(b));
    assert(there(gives) == !(gives is Missing));
    let both = seq![double(a), double(b)];
    assert(both[0] == double(a) && both[1] == double(b));
    lemma_double_is_real(a);
    lemma_double_is_real(b);
}

/// The meaning of a call is that of its two values.
#[verifier::spinoff_prover]
proof fn lemma_pair_given(q: Asked, of: Pair, name: Text, args: Seq<(Text, Arg)>)
    requires
        pair_of(name) == Some(of),
    ensures
        math_given(q, name, args) == (match (
            input_of(q, args, first_of(of), false),
            input_of(q, args, second_of(of), !(of is Atan2)),
        ) {
            (Some(a), Some(b)) => pair_said(of, a, b),
            _ => None,
        }),
{
    hide(double);
    hide(floor_of);
    hide(modulo);
    hide(real_call);
    hide(number_or_field);
    hide(named_value);
    reveal(input_of);
    reveal(pair_gives);
    letters!["math:mod" "math:pow" "math:arctan2"];
}

/// What a function gives of two doubles is one value.
proof fn lemma_pair_one(of: Pair, a: Value, b: Value)
    ensures
        one_string(pair_gives(of, a, b)),
        !(pair_gives(of, a, b) is List),
{
    reveal(pair_gives);
}

/// What is said of a call is one value.
pub proof fn lemma_one_of_pair(q: Asked, of: Pair, name: Text, args: Seq<(Text, Arg)>)
    requires
        pair_of(name) == Some(of),
    ensures
        math_given(q, name, args) matches Some(v) ==> one_string(v),
{
    hide(double);
    lemma_pair_given(q, of, name, args);
    if let (Some(a), Some(b)) = (
        input_of(q, args, first_of(of), false),
        input_of(q, args, second_of(of), !(of is Atan2)),
    ) {
        lemma_pair_one(of, double(a), double(b));
    }
}

/// The function of the module for a power, or for an angle.
spec fn real_of(power: bool) -> means::Function {
    if power {
        means::Function::Pow
    } else {
        means::Function::Atan2
    }
}

/// What it gives of two doubles.
spec fn real_gives(power: bool, a: Value, b: Value) -> Value {
    real_call(
        if power {
            RealFunction::Pow
        } else {
            RealFunction::Atan2
        },
        a,
        b,
    )
}

/// A call of it on two doubles, or on what is missing, gives that.
#[verifier::spinoff_prover]
proof fn lemma_real_called(
    e: Env,
    is_power: bool,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        a is Real || a is Missing,
        b is Real || b is Missing,
    ensures
        call(e, real_of(is_power), seq![a, b], false, inner) == Ok::<Value, Stop>(
            real_gives(is_power, a, b),
        ),
{
    reveal(call);
    reveal(function);
    let f = real_of(is_power);
    let own = seq![a, b];
    assert(!reads_lists(f));
    assert(one(a) == a && one(b) == b);
    assert(own.map_values(|v: Value| one(v)) =~= own);
    assert(own[0] == a && own[1] == b);
    assert(!some_list(own, 0));
    if a is Missing || b is Missing {
        assert(some_missing(own));
        assert(number(a) is None || number(b) is None);
    } else {
        assert(!some_missing(own));
        assert(power(a, b) == real_call(RealFunction::Pow, a, b));
    }
}

} // verus!

/// The function that a name is.
#[verus_spec(r => ensures r == pair_of(name@))]
pub fn pair(name: &str) -> Option<Pair> {
    if name == "math:mod" {
        Some(Pair::Mod)
    } else if name == "math:pow" {
        Some(Pair::Pow)
    } else if name == "math:arctan2" {
        Some(Pair::Atan2)
    } else {
        None
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The value of a parameter as a double, and whether it is a field only while the vendor
    /// does not say `*` for it.
    #[verus_spec(r =>
        ensures
            r matches Some((t, hedged)) ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> (
                if hedged && other(q, "parameter_default"@) {
                    input_of(q, args_of(*call), name@, written) is None
                } else {
                    input_of(q, args_of(*call), name@, written) matches Some(v) && worth(w, t, s, double(v))
                }),
            r is None ==> forall|q: Asked| #[trigger] input_of(q, args_of(*call), name@, written) is None,
    )]
    fn number_in(
        &self,
        call: &Call,
        name: &str,
        written: bool,
        cols: &Columns,
    ) -> Option<(Term, bool)> {
        proof! {
            reveal(input_of);
            lemma_argument(call.args@, name@);
        }
        let arg = given(call, name)?;
        match arg.literal() {
            Some(number) if written && writes_number(characters(number.as_str()).as_slice()) => {
                return Some((self.double_of(number.as_str(), arg.at), false));
            }
            _ => {}
        }
        let (column, hedged) = match field_in(arg) {
            Named::Nothing => return None,
            Named::Field(column) => (column, false),
            Named::Default(column) => (column, true),
        };
        let r = self.as_double(column.as_str(), arg.at, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies (
                if hedged && other(q, "parameter_default"@) {
                    input_of(q, args_of(*call), name@, written) is None
                } else {
                    input_of(q, args_of(*call), name@, written) matches Some(v) && worth(w, r, s, double(v))
                }) by {
                assert(worth(w, r, s, double(field(q, column@))));
                assert(field_named(q, *arg) == (if hedged && other(q, "parameter_default"@) { None } else { Some(column@) }));
            }
        }
        Some((r, hedged))
    }

    /// A number that the query writes, as a double.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, double(Value::Str(raw@))),
    )]
    fn double_of(&self, raw: &str, at: ByteSpan) -> Term {
        let (read, _) = self.a_number(raw, at);
        proof_decl! { let ghost tested = read; }
        let r = term(&self.s, cast::number(read), at);
        proof! {
            let v = written_number(raw@);
            lemma_double_kind(v);
            assert(number(v) == number(Value::Str(raw@)));
            assert(double(v) == double(Value::Str(raw@)));
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, double(Value::Str(raw@))) by {
                assert(worth(w, tested, s, v));
            }
        }
        r
    }

    /// A power, or the angle of two sides, of two doubles.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) && (u is Real || u is Missing) && (v is Real || v is Missing)
                    ==> worth(w, r, s, real_gives(is_power, u, v)),
    )]
    fn real_pair(&self, is_power: bool, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let name = if is_power { "pow" } else { "atan2" };
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let made = Term::call(name, args);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            let f = real_of(is_power);
            assert(asked =~= seq![x, y]);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
            t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(asked), xs)) by {
                assert(says_term(first.formal(), t));
                names!();
                lemma_calls(name@, each(asked));
                let deep = lemma_called(first.formal(), name@, each(asked), t);
                reveal(form::function_form);
            }
            assert(made_call(r, f, asked));
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) && (u is Real || u is Missing) && (v is Real || v is Missing)
                    implies worth(w, r, s, real_gives(is_power, u, v)) by {
                let values = seq![u, v];
                let gives = real_gives(is_power, u, v);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                    call(w.env, f, values, false, inner) == Ok::<Value, Stop>(gives) by {
                    lemma_real_called(w.env, is_power, u, v, inner);
                }
                assert(comes_out(w.env, f, values, gives));
                lemma_call_worth(w, r, f, asked, s, values, gives);
            }
        }
        r
    }

    /// What a function gives of two doubles.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) && (u is Real || u is Missing) && (v is Real || v is Missing)
                    ==> worth(w, r, s, pair_gives(of, u, v)),
    )]
    fn pair_made(&self, of: Pair, a: Term, b: Term, at: ByteSpan) -> Term {
        proof! { reveal(pair_gives); }
        match of {
            Pair::Mod => {
                let (a, b) = (self.floored(a, at), self.floored(b, at));
                self.remainder_of(a, b, at)
            }
            Pair::Pow => self.real_pair(true, a, b, at),
            Pair::Atan2 => self.real_pair(false, a, b, at),
        }
    }

    /// The whole number at or below a number.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, a, s, v) ==> worth(w, r, s, floor_of(v)),
    )]
    fn floored(&self, a: Term, at: ByteSpan) -> Term {
        proof! { reveal_strlit("floor"); names!(); }
        proof_decl! { let ghost x = a; }
        let r = self.calling_one("floor", a, at);
        proof! {
            assert(super::made::plain_one("floor"@) == Some(means::Function::Floor));
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, x, s, v) implies worth(w, r, s, floor_of(v)) by {
                super::made::lemma_one_worth(w, r, means::Function::Floor, x, s, v);
            }
        }
        r
    }

    /// A `math:` function of two numbers.
    #[verus_spec(r =>
        requires
            pair_of(call.name@) == Some(of),
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                    w,
                    r,
                    s,
                    match math_given(q, call.name@, args_of(*call)) {
                        Some(v) => v,
                        None => v0,
                    },
                ),
    )]
    pub(in crate::cql) fn math_two(
        &self,
        of: Pair,
        call: &Call,
        cols: &Columns,
        boxed: Term,
    ) -> Term {
        let (first, second) = match of {
            Pair::Mod => ("field", "divisor"),
            Pair::Pow => ("field", "exponent"),
            Pair::Atan2 => ("y", "x"),
        };
        proof! {
            assert forall|q: Asked| #[trigger] math_given(q, call.name@, args_of(*call)) == (match (
                input_of(q, args_of(*call), first_of(of), false),
                input_of(q, args_of(*call), second_of(of), !(of is Atan2)),
            ) {
                (Some(a), Some(b)) => pair_said(of, a, b),
                _ => None,
            }) by {
                lemma_pair_given(q, of, call.name@, args_of(*call));
            }
        }
        let Some((a, hedged)) = self.number_in(call, first, false, cols) else {
            return boxed;
        };
        let may_write = !matches!(of, Pair::Atan2);
        let Some((b, too)) = self.number_in(call, second, may_write, cols) else {
            return boxed;
        };
        proof_decl! { let ghost (x, y) = (a, b); }
        let r = self.unless_pair(of, a, b, hedged || too, boxed, cols, call.at);
        proof! {
            let either = hedged || too;
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) implies worth(
                w,
                r,
                s,
                match math_given(q, call.name@, args_of(*call)) {
                    Some(v) => v,
                    None => v0,
                },
            ) by {
                let one = input_of(q, args_of(*call), first@, false);
                let two = input_of(q, args_of(*call), second@, may_write);
                if !(either && other(q, "parameter_default"@)) {
                    assert(worth(w, x, s, double(one->0)));
                    assert(worth(w, y, s, double(two->0)));
                    reveal(said_or);
                }
            }
        }
        r
    }

    /// What it gives where the two numbers are there and it has a value, else the box; and
    /// the box where a parameter's default is open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, u: Value, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, a, s, double(u)), worth(w, b, s, double(v)), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && !(hedged && other(q, "parameter_default"@)) && worth(w, a, s, double(u))
                    && worth(w, b, s, double(v)) && worth(w, boxed, s, v0) ==> worth(
                    w,
                    r,
                    s,
                    said_or(of, u, v, v0),
                ),
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && hedged && other(q, "parameter_default"@) && worth(w, boxed, s, v0) ==> worth(w, r, s, v0),
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "the two numbers, their box and where they stand"
    )]
    fn unless_pair(
        &self,
        of: Pair,
        a: Term,
        b: Term,
        hedged: bool,
        boxed: Term,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (x, y, other_box) = (a, b, boxed); }
        let again = boxed.again();
        proof_decl! { let ghost copy = again; }
        let chosen = self.pair_or(of, a, b, again, at);
        proof_decl! { let ghost built = chosen; }
        let r = self.hedged(chosen, hedged, boxed, cols, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, u: Value, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, x, s, double(u)), worth(w, y, s, double(v)), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && !(hedged && other(q, "parameter_default"@)) && worth(w, x, s, double(u))
                    && worth(w, y, s, double(v)) && worth(w, other_box, s, v0) implies worth(w, r, s, said_or(of, u, v, v0)) by {
                assert(worth(w, copy, s, v0));
                assert(worth(w, built, s, said_or(of, u, v, v0)));
            }
        }
        r
    }

    /// What it gives, and the other term where the two numbers are there and it gives none.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value, v0: Value|
                #![trigger worth(w, a, s, double(u)), worth(w, b, s, double(v)), worth(w, other, s, v0)]
                worth(w, a, s, double(u)) && worth(w, b, s, double(v)) && worth(w, other, s, v0) ==> worth(
                    w,
                    r,
                    s,
                    said_or(of, u, v, v0),
                ),
    )]
    fn pair_or(&self, of: Pair, a: Term, b: Term, other: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y, z) = (a, b, other); }
        let (one, two) = (a.again(), b.again());
        proof_decl! { let ghost (x1, y1) = (one, two); }
        let known = self.both_there(one, two, at);
        proof_decl! { let ghost inputs = known; }
        let made = self.pair_made(of, a, b, at);
        proof_decl! { let ghost value = made; }
        let r = self.open_past(known, made, other, at);
        proof! {
            assert forall|w: World, s: Scope, u: Value, v: Value, v0: Value|
                #![trigger worth(w, x, s, double(u)), worth(w, y, s, double(v)), worth(w, z, s, v0)]
                worth(w, x, s, double(u)) && worth(w, y, s, double(v)) && worth(w, z, s, v0) implies worth(
                w,
                r,
                s,
                said_or(of, u, v, v0),
            ) by {
                let (c, d) = (double(u), double(v));
                lemma_double_is_real(u);
                lemma_double_is_real(v);
                assert(worth(w, x1, s, c) && worth(w, y1, s, d));
                assert(true_when(w, inputs, s, there(c) && there(d)));
                assert(worth(w, value, s, pair_gives(of, c, d)));
                lemma_pair_one(of, c, d);
                lemma_said_or(of, u, v, v0);
            }
        }
        r
    }
}
