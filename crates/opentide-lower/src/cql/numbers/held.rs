//! The number whose bits the `bitfield:` functions read, as `held_number` has it: digits,
//! after a `-` or nothing, that fit 64 bits with a sign.
//!
//! The module reads the text as a number, asks that it be an `int` (which a number is just
//! where it is a sign and digits that fit) and that it not start with a `+`.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get, some_list, some_missing, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast, int_value, number, operand, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, fits, int_text, is_number, leading, read_number, starts, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, two_to, value_at};
use vstd::prelude::*;

use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says_function, says_term, terms_say};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Fraction;
use crate::words::{Case, Kind};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::compared::{meant, text_is};
#[cfg(verus_keep_ghost)]
use super::super::expr::vendors_worth;
#[cfg(verus_keep_ghost)]
use super::super::expr::{Ty, has_value};
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_field_one;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::settled;
#[cfg(verus_keep_ghost)]
use super::super::flow::flags::flag_says;
#[cfg(verus_keep_ghost)]
use super::super::flow::{asked, holds_field, sound, vendors};
#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::holding::holds_text;
use super::super::holding::text_in;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, lemma_field_seen};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::held_number;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows;
#[cfg(verus_keep_ghost)]
use super::super::steps::flag_open;
#[cfg(verus_keep_ghost)]
use super::super::terms::by_name;
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

/// The names of functions, letter by letter.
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
            "call" "args" "lists" "missing"
        ]
    };
}

verus! {

// ---- What the module reads
/// The text of a value, or nothing.
pub(in crate::cql) open spec fn texted(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(s),
        None => Value::Missing,
    }
}

/// `0` added to what is the text of a value, which reads it as a number.
pub(in crate::cql) open spec fn summed(v: Value) -> Value {
    match as_text(v) {
        Some(s) => arithmetic(Operation::Add, Value::Str(s), Value::Int(0)),
        None => Value::Missing,
    }
}

/// Whether the text of a value starts with a `+`.
pub(in crate::cql) open spec fn plussed(v: Value) -> bool {
    as_text(v) matches Some(s) && s.len() > 0 && s[0] == '+'
}

/// What a flag gives of a value, where `other` stands for one whose bits are not read.
#[verifier::opaque]
pub(in crate::cql) open spec fn flagged(v: Value, at: nat, only_true: bool, other: Value) -> Value {
    match held_number(v) {
        Some(n) => if rows::bit(n, at) {
            Value::Str("true"@)
        } else if only_true {
            Value::Missing
        } else {
            Value::Str("false"@)
        },
        None => other,
    }
}

/// What the meaning says of a flag is that, where a value that is not there has
/// nothing to stand for it.
proof fn lemma_flag_says(
    q: Asked,
    number: Text,
    at: nat,
    only_true: bool,
    open: spec_fn(Asked) -> Value,
)
    ensures
        flag_says(number, at, only_true, open)(q) == flagged(
            field(q, number),
            at,
            only_true,
            if field(q, number) is Missing {
                Value::Missing
            } else {
                open(q)
            },
        ),
{
    reveal(flagged);
    if field(q, number) is Missing {
        lemma_held(field(q, number));
    }
}

/// The terms of a flag make what the meaning says of it: `read` and its copies
/// hold the number's field, `boxed` the box of the call, `found` what the box has
/// under the flag's name and `other` that where the field is there.
pub(in crate::cql) proof fn lemma_flag_row(
    of: Place,
    r: Term,
    tested: Term,
    numbered: Term,
    boxed: Term,
    name: Term,
    found: Term,
    other: Term,
    number: Text,
    bit: nat,
    only_true: bool,
    call: Call,
    key: Text,
    depth: nat,
)
    requires
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(w, tested, s, field(q, number)) && worth(
                w,
                numbered,
                s,
                field(q, number),
            ),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        by_name(found, "get"@, seq![boxed, name]),
        forall|w: World, s: Scope| #[trigger] worth(w, name, s, Value::Str(key)),
        forall|w: World, s: Scope, v: Value, o: Value|
            #![trigger worth(w, tested, s, v), worth(w, found, s, o)]
            worth(w, tested, s, v) && worth(w, found, s, o) ==> worth(
                w,
                other,
                s,
                if there(v) {
                    o
                } else {
                    Value::Missing
                },
            ),
        forall|w: World, s: Scope, v: Value, o: Value|
            #![trigger worth(w, numbered, s, v), worth(w, other, s, o)]
            worth(w, numbered, s, v) && one(v) == v && worth(w, other, s, o) ==> worth(
                w,
                r,
                s,
                flagged(v, bit, only_true, o),
            ),
    ensures
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(
                w,
                r,
                s,
                flag_says(number, bit, only_true, flag_open(call, key, depth))(q),
            ),
{
    let open = flag_open(call, key, depth);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies worth(
        w,
        r,
        s,
        flag_says(number, bit, only_true, open)(q),
    ) by {
        let v = field(q, number);
        lemma_field_seen(of, q, w, s, number);
        lemma_field_one(q, number);
        assert(there(v) == !(v is Missing));
        let answer_ = vendors_worth(call, depth)(q);
        assert(worth(w, boxed, s, answer_) && one_string(answer_));
        assert(worth(w, name, s, Value::Str(key)));
        lemma_under_name(w, found, boxed, name, s, answer_, key);
        assert(open(q) == get(answer_, Value::Str(key)));
        let elsewhere = if v is Missing {
            Value::Missing
        } else {
            open(q)
        };
        assert(worth(w, tested, s, v));
        assert(worth(w, other, s, elsewhere));
        assert(worth(w, numbered, s, v));
        lemma_flag_says(q, number, bit, only_true, open);
    }
}

/// The number is held just where the sum is an `int` and no `+` stands first, and it is
/// that `int`.
pub(in crate::cql) proof fn lemma_held(v: Value)
    ensures
        held_number(v) == if summed(v) is Int && !plussed(v) {
            Some(summed(v)->Int_0 as int)
        } else {
            None
        },
        summed(v) is Int ==> fits(summed(v)->Int_0 as int),
{
    match as_text(v) {
        Some(s) => {
            lemma_sum(s);
            lemma_read(s);
        },
        None => {
            assert(unsigned(Seq::<char>::empty()).len() == 0);
        },
    }
}

/// The sum of a text is an `int` where the text reads as one.
proof fn lemma_sum(s: Text)
    ensures
        arithmetic(Operation::Add, Value::Str(s), Value::Int(0)) is Int <==> read_number(
            s,
        ) matches Some(Value::Int(_)),
        read_number(s) matches Some(Value::Int(x)) ==> arithmetic(
            Operation::Add,
            Value::Str(s),
            Value::Int(0),
        ) == Value::Int(x) && fits(x as int),
{
    reveal(int_value);
    assert(number(Value::Str(s)) == read_number(s));
    assert(operand(Value::Str(s)) == read_number(s));
    assert(operand(Value::Int(0)) == Some(Value::Int(0)));
}

/// A text reads as an `int` where it is a sign and digits that fit, as
/// `rows::whole` has a sign and digits.
pub(super) proof fn lemma_read(s: Text)
    ensures
        read_number(s) matches Some(Value::Int(x)) ==> rows::whole(s) == Some(x as int),
        (rows::whole(s) matches Some(n) && fits(n)) ==> (read_number(s) matches Some(Value::Int(x))
            && x == rows::whole(s)->0),
        !(rows::whole(s) matches Some(n) && fits(n)) ==> !(read_number(s) matches Some(
            Value::Int(_),
        )),
{
    let body = unsigned(s);
    if body.len() > 0 && leading(body) == body.len() {
        assert(body.skip(body.len() as int) =~= Seq::<char>::empty());
        assert(is_number(s));
    } else if leading(body) == body.len() {
        assert(!is_number(s));
    }
}

/// The text of a number is `0` just for `0`.
proof fn lemma_nought(y: int)
    ensures
        int_text(y) =~= seq!['0'] <==> y == 0,
{
    reveal_with_fuel(opentide_semantics::text::decimal, 2);
    if y < 0 {
        assert(int_text(y)[0] == '-');
    } else if y >= 10 {
        let tens = opentide_semantics::text::decimal(y as nat / 10);
        assert(tens.len() >= 1);
        assert(int_text(y).len() >= 2);
    } else {
        let one_digit = opentide_semantics::text::digit(y);
        assert(int_text(y) =~= seq![one_digit]);
        assert(one_digit == '0' <==> y == 0) by {
            assert(y == 0 || y == 1 || y == 2 || y == 3 || y == 4 || y == 5 || y == 6 || y == 7 || y
                == 8 || y == 9);
        }
        assert(seq![one_digit] =~= seq!['0'] <==> one_digit == '0') by {
            assert(seq![one_digit][0] == one_digit);
        }
    }
}

// ---- The bits
/// A bit of 64 is set where `bit_and` with it alone is not 0, as `rows::bit` has it.
pub(in crate::cql) proof fn lemma_bit(x: i64, at: u32)
    requires
        at < 64,
    ensures
        (x & (1i64 << at)) != 0 <==> rows::bit(x as int, at as nat),
{
    let u = #[verifier::truncate]
    (x as u64);
    let b = at as u64;
    assert((x & (1i64 << at)) != 0 <==> ((x as u64) >> (at as u64)) % 2 == 1) by (bit_vector)
        requires
            at < 64u32,
    ;
    vstd::bits::lemma_u64_shr_is_div(u, b);
    lemma_two_to(at as nat);
    let d = two_to(at as nat) as int;
    let q = u as int / d;
    if x >= 0 {
        assert(u as int == x as int);
    } else {
        let y = (-(x + 1)) as u64;
        assert((x as u64) == !((-(x + 1)) as u64)) by (bit_vector)
            requires
                x < 0i64,
        ;
        assert(!y == sub(0xffff_ffff_ffff_ffffu64, y)) by (bit_vector);
        assert(u as int == x as int + 0x1_0000_0000_0000_0000);
        let k = two_to((64 - at) as nat) as int;
        lemma_two_to((64 - at) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds(at as nat, (64 - at) as nat);
        vstd::arithmetic::power2::lemma2_to64();
        assert(k * d == 0x1_0000_0000_0000_0000) by (nonlinear_arith)
            requires
                vstd::arithmetic::power2::pow2(64) == d * k,
                vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000,
        ;
        vstd::arithmetic::div_mod::lemma_hoist_over_denominator(x as int, k, d as nat);
        assert(q == x as int / d + k);
        assert(k == 2 * two_to((63 - at) as nat) as int);
        assert(q % 2 == (x as int / d) % 2);
    }
}

/// The powers of two of the semantics are those of `vstd`.
pub(super) proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) == vstd::arithmetic::power2::pow2(n),
        two_to(n) > 0,
    decreases n,
{
    vstd::arithmetic::power2::lemma_pow2_pos(n);
    if n == 0 {
        vstd::arithmetic::power2::lemma2_to64();
    } else {
        lemma_two_to((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

// ---- Calls
/// A call by one of these names is read as that function.
proof fn lemma_named(r: Term, name: Text, args: Seq<Term>, f: means::Function)
    requires
        by_name(r, name, args),
        name == "add"@ && f == means::Function::Add || name == "type_of"@ && f
            == means::Function::TypeOf || name == "bit_and"@ && f == means::Function::BitAnd || name
            == "get"@ && f == means::Function::Get,
    ensures
        made_call(r, f, args),
{
    names!();
    lemma_calls(name, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(args), xs)) by {
        reveal(says_function);
        reveal(opentide_semantics::form::function_form);
    }
}

/// What these functions give.
proof fn lemma_gives(e: Env, f: means::Function, values: Seq<Value>, v: Value)
    requires
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] one(values[i]) == values[i] && !(
            values[i] is List),
        values.len() == if f == means::Function::TypeOf {
            1int
        } else {
            2int
        },
        f == means::Function::Add ==> values[1] == Value::Int(0) && (values[0] is Str
            || values[0] is Missing) && v == match values[0] {
            Value::Str(s) => arithmetic(Operation::Add, values[0], values[1]),
            _ => Value::Missing,
        },
        f == means::Function::TypeOf ==> v == if values[0] is Missing {
            Value::Missing
        } else {
            Value::Str(type_name(values[0]))
        },
        f == means::Function::BitAnd ==> (values[0] matches Value::Int(x)
            && values[1] matches Value::Int(y) && fits(x as int) && fits(y as int) && v
            == Value::Int(((x as i64) & (y as i64)) as int as _)) || (values[0] is Missing
            && v is Missing),
        f == means::Function::Get ==> values[1] is Str && v == get(values[0], values[1]),
        f == means::Function::Add || f == means::Function::TypeOf || f == means::Function::BitAnd
            || f == means::Function::Get,
    ensures
        comes_out(e, f, values, v),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(v) by {
        let own = values.map_values(|v: Value| one(v));
        assert(own =~= values) by {
            assert forall|i: int| 0 <= i < values.len() implies #[trigger] own[i] == values[i] by {
                assert(one(values[i]) == values[i]);
            }
        }
        reveal(call);
        reveal(function);
        assert(!some_list(own, 0)) by {
            assert forall|i: int| 0 <= i < own.len() implies !(#[trigger] own[i] is List) by {
                assert(one(values[i]) == values[i]);
            }
        }
        if values[0] is Missing {
            assert(f == means::Function::Get ==> v is Missing) by {
                if f == means::Function::Get {
                    lemma_nothing_under(values[0], values[1]->Str_0);
                }
            }
            assert(some_missing(own)) by {
                assert(own[0] is Missing);
            }
        } else {
            assert(!some_missing(own)) by {
                assert forall|i: int| 0 <= i < own.len() implies !(
                #[trigger] own[i] is Missing) by {}
            }
            if f == means::Function::BitAnd {
                assert(whole(own[0]) == Some(values[0]->Int_0 as int));
                assert(whole(own[1]) == Some(values[1]->Int_0 as int));
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The number a value holds, as `0` added to its text, the test that the sum is an
    /// `int` and the test that the text starts with a `+`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, value, s, v)]
                worth(w, value, s, v) && one(v) == v ==> worth(w, r.0, s, summed(v))
                    && true_when(w, r.1, s, summed(v) is Int) && true_when(w, r.2, s, plussed(v)),
    )]
    pub(in crate::cql) fn held(&self, value: Term, at: ByteSpan) -> (Term, Predicate, Predicate) {
        proof_decl! { let ghost asked_of = value; }
        let text = term(&self.s, as_a(value, Kind::Str, None), at);
        proof_decl! { let ghost texted_ = text; }
        let first = text.again();
        let second = text.again();
        proof_decl! { let ghost (one_copy, two_copy) = (first, second); }
        let nought = self.whole(0, at);
        proof_decl! { let ghost zero = nought; }
        let sum = self.two("add", first, nought, at);
        proof_decl! { let ghost added = sum; }
        let again = sum.again();
        proof_decl! { let ghost summed_copy = again; }
        let args = vec![again];
        proof_decl! { let ghost given = args@; }
        let made = Term::call("type_of", args);
        proof_decl! { let ghost bare = made; }
        let kind = term(&self.s, made, at);
        proof_decl! { let ghost typed = kind; }
        let word = term(&self.s, Term::text("int"), at);
        proof_decl! { let ghost int_word = word; }
        let within = Op::Prefix(Choice::of(Case::Exact));
        proof_decl! { let ghost asked = within; }
        let wholly = text_in(kind, within, word);
        let word = term(&self.s, Term::text("+"), at);
        proof_decl! { let ghost plus_word = word; }
        let within = Op::Prefix(Choice::of(Case::Exact));
        proof_decl! { let ghost asked_too = within; }
        let plus = text_in(second, within, word);
        proof! {
            names!();
            assert(by_name(added, "add"@, seq![one_copy, zero]));
            lemma_named(added, "add"@, seq![one_copy, zero], means::Function::Add);
            assert(made_call(typed, means::Function::TypeOf, given)) by {
                lemma_calls("type_of"@, each(given));
                assert forall|x: means::Term| #[trigger] says_term(typed.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && g == means::Function::TypeOf && terms_say(each(given), xs)) by {
                    assert(says_term(bare.formal(), x));
                    reveal(says_function);
                    reveal(opentide_semantics::form::function_form);
                }
            }
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, asked_of, s, v)]
                worth(w, asked_of, s, v) && one(v) == v implies worth(w, added, s, summed(v))
                    && true_when(w, wholly, s, summed(v) is Int) && true_when(w, plus, s, plussed(v)) by {
                let u = texted(v);
                assert(cast(v, Kind::Str, None, Fraction::Cut) == u) by { reveal(cast); }
                assert(worth(w, texted_, s, u));
                assert(worth(w, one_copy, s, u));
                assert(worth(w, two_copy, s, u));
                let n = summed(v);
                assert(worth(w, zero, s, Value::Int(0)));
                let values = seq![u, Value::Int(0)];
                lemma_gives(w.env, means::Function::Add, values, n);
                let both = seq![one_copy, zero];
                assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] both[i], s, values[i]) by {}
                lemma_call_worth(w, added, means::Function::Add, seq![one_copy, zero], s, values, n);
                assert(worth(w, summed_copy, s, n));
                assert(one(n) == n && !(n is List) && !(n is Map)) by {
                    lemma_one_sum(v);
                }
                let k = if n is Missing { Value::Missing } else { Value::Str(type_name(n)) };
                lemma_gives(w.env, means::Function::TypeOf, seq![n], k);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, seq![n][i]) by {}
                lemma_call_worth(w, typed, means::Function::TypeOf, given, s, seq![n], k);
                reveal_strlit("int");
                reveal_strlit("+");
                lemma_text_worth(w, int_word, s, "int"@);
                lemma_text_worth(w, plus_word, s, "+"@);
                assert(one_string(k) && one_string(u));
                assert(true_when(w, wholly, s, holds_text(asked, k, Value::Str("int"@))));
                assert(true_when(w, plus, s, holds_text(asked_too, u, Value::Str("+"@))));
                lemma_int_kind(asked, n);
                lemma_plus(asked_too, v);
            }
        }
        (sum, wholly, plus)
    }

    /// A value where there is one to test, else nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, o: Value|
                #![trigger worth(w, tested, s, v), worth(w, value, s, o)]
                worth(w, tested, s, v) && worth(w, value, s, o) ==> worth(w, r, s, if there(v) { o } else { Value::Missing }),
    )]
    pub(in crate::cql) fn where_there(&self, tested: Term, value: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (of, given) = (tested, value); }
        let there_is = present(&self.s, tested, at);
        proof_decl! { let ghost is_there = there_is; }
        let nothing = term(&self.s, Term::constant(Constant::Missing), at);
        proof_decl! { let ghost gone = nothing; }
        let r = term(&self.s, chosen_if(there_is, value, nothing), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, o: Value|
                #![trigger worth(w, of, s, v), worth(w, given, s, o)]
                worth(w, of, s, v) && worth(w, given, s, o) implies worth(w, r, s, if there(v) { o } else { Value::Missing }) by {
                assert(true_when(w, is_there, s, there(v)));
                lemma_constant_worth(w, Constant::Missing, gone, s);
            }
        }
        r
    }

    /// `"true"` or `"false"` by a bit of the number that a value holds, and `other`
    /// where it holds none.
    #[verus_spec(r =>
        requires
            bit < 64,
        ensures
            forall|w: World, s: Scope, v: Value, o: Value|
                #![trigger worth(w, value, s, v), worth(w, other, s, o)]
                worth(w, value, s, v) && one(v) == v && worth(w, other, s, o) ==> worth(w, r, s, flagged(v, bit as nat, only_true, o)),
    )]
    pub(in crate::cql) fn by_its_bit(
        &self,
        value: Term,
        bit: u32,
        only_true: bool,
        other: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (of, else_) = (value, other); }
        let second = other.again();
        proof_decl! { let ghost others_too = second; }
        let (n, wholly, plus) = self.held(value, at);
        proof_decl! { let ghost (sum, is_int, is_plus) = (n, wholly, plus); }
        let set = self.bit_is_set(&n, bit, at);
        proof_decl! { let ghost is_set = set; }
        let yes = term(&self.s, Term::text("true"), at);
        proof_decl! { let ghost yes_ = yes; }
        let no = if only_true {
            Term::constant(Constant::Missing)
        } else {
            Term::text("false")
        };
        proof_decl! { let ghost bare = no; }
        let no = term(&self.s, no, at);
        proof_decl! { let ghost no_ = no; }
        let shown = term(&self.s, chosen_if(set, yes, no), at);
        proof_decl! { let ghost by_bit_ = shown; }
        let known = term(&self.s, chosen_if(wholly, shown, second), at);
        proof_decl! { let ghost known_ = known; }
        let r = term(&self.s, chosen_if(plus, other, known), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, o: Value|
                #![trigger worth(w, of, s, v), worth(w, else_, s, o)]
                worth(w, of, s, v) && one(v) == v && worth(w, else_, s, o) implies worth(w, r, s, flagged(v, bit as nat, only_true, o)) by {
                reveal(flagged);
                lemma_held(v);
                assert(worth(w, others_too, s, o));
                assert(worth(w, sum, s, summed(v)));
                assert(true_when(w, is_int, s, summed(v) is Int));
                assert(true_when(w, is_plus, s, plussed(v)));
                lemma_text_worth(w, yes_, s, "true"@);
                let off = if only_true { Value::Missing } else { Value::Str("false"@) };
                if only_true {
                    lemma_constant_worth(w, Constant::Missing, no_, s);
                } else {
                    lemma_text_worth(w, no_, s, "false"@);
                }
                assert(worth(w, no_, s, off));
                if summed(v) is Int {
                    let x = summed(v)->Int_0 as int as i64;
                    assert(worth(w, sum, s, Value::Int(x as int as _)));
                    assert(true_when(w, is_set, s, rows::bit(x as int, bit as nat)));
                    let lit = if rows::bit(x as int, bit as nat) { Value::Str("true"@) } else { off };
                    assert(worth(w, by_bit_, s, lit));
                    assert(worth(w, known_, s, lit));
                } else {
                    assert(worth(w, known_, s, o));
                }
            }
        }
        r
    }

    /// The test that a bit of the number is set, where there is a number.
    #[verus_spec(r =>
        requires
            bit < 64,
        ensures
            forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) ==> true_when(w, r, s, rows::bit(x as int, bit as nat)),
    )]
    pub(in crate::cql) fn bit_is_set(&self, number: &Term, bit: u32, at: ByteSpan) -> Predicate {
        let mask = 1_i64 << bit;
        let copy = number.again();
        proof_decl! { let ghost held_ = copy; }
        let other = self.whole(mask, at);
        proof_decl! { let ghost masked = other; }
        let both = self.two("bit_and", copy, other, at);
        proof_decl! { let ghost anded = both; }
        let text = term(&self.s, as_a(both, Kind::Str, None), at);
        proof_decl! { let ghost written = text; }
        let r = self.against_text(text, Op::Eq(None), "0", true, at);
        proof! {
            names!();
            lemma_named(anded, "bit_and"@, seq![held_, masked], means::Function::BitAnd);
            assert forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) implies true_when(w, r, s, rows::bit(x as int, bit as nat)) by {
                let v = Value::Int(x as int as _);
                assert(worth(w, held_, s, v));
                assert(worth(w, masked, s, Value::Int(mask as int as _)));
                let y = x & mask;
                let both_ = Value::Int(y as int as _);
                let values = seq![v, Value::Int(mask as int as _)];
                lemma_gives(w.env, means::Function::BitAnd, values, both_);
                let pair = seq![held_, masked];
                assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] pair[i], s, values[i]) by {}
                lemma_call_worth(w, anded, means::Function::BitAnd, seq![held_, masked], s, values, both_);
                let t = Value::Str(int_text(y as int));
                assert(cast(both_, Kind::Str, None, Fraction::Cut) == t) by { reveal(cast); }
                assert(worth(w, written, s, t));
                assert(one_string(t));
                reveal_strlit("0");
                assert("0"@ =~= seq!['0']);
                lemma_nought(y as int);
                assert(meant(Op::Eq(None)) == means::Op::Eq);
                assert(text_is(t, means::Op::Eq, "0"@) == (y == 0)) by {
                    assert(int_text(y as int) =~= seq!['0'] <==> y == 0);
                }
                lemma_bit(x, bit);
            }
        }
        r
    }
}

verus! {

/// What is one string has nothing under a name.
proof fn lemma_nothing_under(v: Value, name: Text)
    requires
        !(v is Map),
        !(v is List),
    ensures
        get(v, Value::Str(name)) == Value::Missing,
{
    let found = listed(v).map_values(
        |x: Value|
            if one(x) is Map {
                value_at(one(x)->Map_0, name)
            } else {
                Value::Missing
            },
    );
    assert(listed(v) =~= seq![v]);
    assert(one(v) == v);
    assert(found =~= seq![Value::Missing]);
    let each = found.map_values(|x: Value| listed(x));
    assert(each =~= seq![seq![Value::Missing]]);
    reveal_with_fuel(vstd::seq::Seq::flatten, 2);
    assert(each.drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(each.flatten() =~= seq![Value::Missing]);
    reveal_with_fuel(vstd::seq::Seq::filter, 2);
    assert(seq![Value::Missing].drop_last() =~= Seq::<Value>::empty());
    assert(each.flatten().filter(|x: Value| !(x is Missing)).len() == 0);
}

/// `get` of a box's value and a name is worth what is under the name.
proof fn lemma_under_name(w: World, r: Term, of: Term, name: Term, at: Scope, v: Value, key: Text)
    requires
        by_name(r, "get"@, seq![of, name]),
        worth(w, of, at, v),
        worth(w, name, at, Value::Str(key)),
        one_string(v),
    ensures
        worth(w, r, at, get(v, Value::Str(key))),
{
    lemma_named(r, "get"@, seq![of, name], means::Function::Get);
    let values = seq![v, Value::Str(key)];
    let u = get(v, Value::Str(key));
    lemma_gives(w.env, means::Function::Get, values, u);
    let both = seq![of, name];
    assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] both[i], at, values[i]) by {}
    lemma_call_worth(w, r, means::Function::Get, seq![of, name], at, values, u);
}

/// What a flag's field gets is what a field may hold.
pub(in crate::cql) proof fn lemma_flag_holds(
    names: Names,
    query: Text,
    cols: Layout,
    number: Text,
    at: nat,
    only_true: bool,
    call: Call,
    key: Text,
    depth: nat,
)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
    ensures
        holds_field(
            names,
            query,
            cols,
            flag_says(number, at, only_true, flag_open(call, key, depth)),
            false,
        ),
{
    let says = flag_says(number, at, only_true, flag_open(call, key, depth));
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = says(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (false ==> numeral(v) || v is Missing)
    } by {
        let q = asked(ground(w), query, cols, row);
        assert((names.given)(ground(w)));
        assert(vendors(ground(w)));
        assert(q.env == w.env);
        let answer_ = vendors_worth(call, depth)(q);
        assert(one_string(answer_));
        lemma_nothing_under(answer_, key);
        assert(flag_open(call, key, depth)(q) == Value::Missing);
    }
}

/// The sum of a text is one value.
proof fn lemma_one_sum(v: Value)
    ensures
        one(summed(v)) == summed(v),
        !(summed(v) is List),
        !(summed(v) is Map),
{
    reveal(int_value);
}

/// Only the name of an `int` starts with `int`.
proof fn lemma_int_kind(op: Op, n: Value)
    requires
        op is Prefix,
        !(n is List),
    ensures
        holds_text(
            op,
            if n is Missing {
                Value::Missing
            } else {
                Value::Str(type_name(n))
            },
            Value::Str("int"@),
        ) == (n is Int),
{
    reveal_strlit("int");
    reveal_strlit("bool");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("map");
    if !(n is Missing) {
        let name = type_name(n);
        if n is Int {
            assert(name.take(3) =~= "int"@);
        } else if 3 <= name.len() {
            assert(name.take(3)[0] == name[0] && name.take(3)[1] == name[1]);
        }
    }
}

/// To start with `+` is to have it first.
proof fn lemma_plus(op: Op, v: Value)
    requires
        op is Prefix,
    ensures
        holds_text(op, texted(v), Value::Str("+"@)) == plussed(v),
{
    reveal_strlit("+");
    match as_text(v) {
        Some(s) => {
            if s.len() > 0 {
                assert(s.take(1) =~= seq![s[0]]);
                assert("+"@ =~= seq!['+']);
                if s.take(1) == "+"@ {
                    assert(s.take(1)[0] == '+');
                }
            }
        },
        None => {},
    }
}

} // verus!
