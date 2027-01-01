//! `bit_and`, `bit_or` and `bit_xor` of two numbers. Splunk takes a whole number from 0 below
//! 2 to the 53rd, and reads a field's text without the spaces at its ends.
use super::Val;
use super::called::both;
#[cfg(verus_keep_ghost)]
use super::called::two_hold;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::doubles::{SIGN, lemma_same_double};
use super::number_calls::as_number;
#[cfg(verus_keep_ghost)]
use super::numbers_said::{bit_held, is_numeric, is_worth_given, lemma_number_said, lemma_read};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_numbers, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
use super::sides::weighed;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, may_be_text, side, told_both};
use super::texted::without;
#[cfg(verus_keep_ghost)]
use super::texted::{cut_at, lemma_end_alike, lemma_start_alike, per_each};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, compare_holds, cut_free, lemma_cut_free_chain, made_said, told_covered,
    told_made, told_val,
};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_calls, made_call};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, says_function, says_term, terms_say};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{
    bit_number, bit_operand, bitwise, blank, given, has_blank, unspaced,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::cut_ends;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
use crate::spl::plain::{Expr, Sign};
use crate::spl::table::{Kind, Table, whole as whole_term};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::worked::{Work, first_there, only_where, work};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, fraction, is_finite, number, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::lemma_two_grows;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_exponent, is_number, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, listed, one, scaled, two_to};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The greatest number that a bit function takes.
#[verus_verify]
const MOST: i64 = 0x1F_FFFF_FFFF_FFFF;

/// What is done with the bits.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Bits {
    /// Those of both.
    And,
    /// Those of either.
    Or,
    /// Those of one alone.
    Xor,
}

verus! {

impl Bits {
    /// Its name, in SPL and in a module.
    pub(super) open spec fn name(self) -> Text {
        match self {
            Bits::And => "bit_and"@,
            Bits::Or => "bit_or"@,
            Bits::Xor => "bit_xor"@,
        }
    }

    spec fn function(self) -> means::Function {
        match self {
            Bits::And => means::Function::BitAnd,
            Bits::Or => means::Function::BitOr,
            Bits::Xor => means::Function::BitXor,
        }
    }

    /// What it gives of two.
    spec fn on(self, x: i64, y: i64) -> i64 {
        match self {
            Bits::And => x & y,
            Bits::Or => x | y,
            Bits::Xor => x ^ y,
        }
    }

    /// What it gives of two values in a module.
    spec fn gives(self, a: Value, b: Value) -> Value {
        match (whole(a), whole(b)) {
            (Some(x), Some(y)) => Value::Int(self.on(x as i64, y as i64) as int),
            _ => Value::Missing,
        }
    }
}

/// It is read as its function.
#[verifier::spinoff_prover]
proof fn lemma_bits_read(of: Bits, args: opentide_semantics::json::Json, f: means::Function)
    requires
        says_function(call_json(of.name(), args), f),
    ensures
        f == of.function(),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
        "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log"
        "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time"
        "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct"
        "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor"];
    reveal(says_function);
    reveal(opentide_semantics::form::function_form);
    lemma_calls(of.name(), args);
}

/// What it gives, wherever it stands.
#[verifier::spinoff_prover]
proof fn lemma_bits_give(e: opentide_semantics::env::Env, of: Bits, a: Value, b: Value)
    ensures
        comes_out(e, of.function(), seq![a, b], of.gives(a, b)),
{
    use opentide_semantics::env::{Fate, Stop};
    use opentide_semantics::function::{call, function, some_list, some_missing};
    let given = seq![a, b];
    let args = given.map_values(|v: Value| one(v));
    super::numbered::lemma_number_of_one(a);
    super::numbered::lemma_number_of_one(b);
    assert(args =~= seq![one(a), one(b)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, of.function(), given, false, inner) == Ok::<Value, Stop>(of.gives(a, b)) by {
        reveal(call);
        assert(args[0] == one(a) && args[1] == one(b));
        if some_missing(args) {
        } else if some_list(args, 0) {
        } else {
            reveal(function);
        }
    }
}

// ---- A field's text without its spaces
/// Digits have no white space.
proof fn lemma_no_blank_leads(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> !blank(#[trigger] s[i]),
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        let t = s.skip(1);
        lemma_no_blank_leads(t);
        assert forall|i: int| 0 <= i < leading(s) implies !blank(#[trigger] s[i]) by {
            if i > 0 {
                assert(t[i - 1] == s[i]);
            }
        }
    }
}

/// The exponent has none.
proof fn lemma_no_blank_exponent(s: Text)
    requires
        is_exponent(s),
    ensures
        !has_blank(s),
{
    if s.len() > 0 {
        let after = s.skip(1);
        let digits = unsigned(after);
        lemma_no_blank_leads(digits);
        let from = s.len() - digits.len();
        assert forall|i: int| 0 <= i < s.len() implies !blank(#[trigger] s[i]) by {
            if i >= from {
                assert(digits[i - from] == s[i]);
            } else if i == 1 {
                assert(after[0] == s[1]);
            }
        }
    }
}

/// A text with white space is no number.
#[verifier::spinoff_prover]
proof fn lemma_no_blank(s: Text)
    requires
        is_number(s),
    ensures
        !has_blank(s),
{
    let body = unsigned(s);
    let n = leading(body) as int;
    let rest = body.skip(n);
    let from = s.len() - body.len();
    lemma_no_blank_leads(body);
    let dotted = rest.len() > 0 && rest[0] == '.';
    let after = rest.skip(1);
    let m = leading(after) as int;
    if dotted {
        lemma_no_blank_leads(after);
        lemma_no_blank_exponent(after.skip(m));
    } else {
        lemma_no_blank_exponent(rest);
    }
    assert forall|i: int| 0 <= i < s.len() implies !blank(#[trigger] s[i]) by {
        let j = i - from;
        if j >= 0 {
            assert(body[j] == s[i]);
            if j >= n {
                let k = j - n;
                assert(rest[k] == s[i]);
                if dotted && k >= 1 {
                    assert(after[k - 1] == s[i]);
                    if k - 1 >= m {
                        assert(after.skip(m)[k - 1 - m] == s[i]);
                    }
                }
            }
        }
    }
}

/// A text without the spaces at its ends, as the module cuts them.
spec fn unended(s: Text) -> Text {
    cut_ends(true, true, " "@, s)
}

/// They are the meaning's.
#[verifier::spinoff_prover]
proof fn lemma_unended(s: Text)
    ensures
        unspaced(s) matches Some(t) ==> t == unended(s),
        !has_blank(s) ==> unended(s) == s,
{
    use opentide_semantics::function::{trimmed_end, trimmed_start};
    letters![" "];
    let own = |c: char| " "@.contains(c);
    let of = |c: char| c == ' ';
    assert forall|c: char| #[trigger] own(c) == of(c) by {
        assert(" "@[0] == ' ');
    }
    lemma_start_alike(s, own, of);
    lemma_end_alike(trimmed_start(s, of), own, of);
    if !has_blank(s) && s.len() > 0 {
        assert(!blank(s[0]));
        assert(!blank(s[s.len() - 1]));
    }
}

/// Without a text there is none of its number.
spec fn cut_text(v: Value) -> Value {
    match as_kind(v, crate::words::Kind::Str, None) {
        Value::Str(s) => Value::Str(unended(s)),
        _ => Value::Missing,
    }
}

/// What the module reads of an operand: a field as the number it is, or the one that its text
/// is without the spaces at its ends.
spec fn read_of(field: bool, v: Value) -> Value {
    if field {
        let own = arithmetic(Operation::Multiply, v, Value::Int(1));
        if own is Missing {
            arithmetic(Operation::Multiply, cut_text(v), Value::Int(1))
        } else {
            own
        }
    } else {
        v
    }
}

/// A number that a module holds, or none.
spec fn is_kept(m: Value) -> bool {
    match m {
        Value::Int(n) => opentide_semantics::text::fits(n),
        Value::Real(bits) => is_finite(bits),
        _ => m is Missing,
    }
}

/// Once a number is the number.
#[verifier::spinoff_prover]
proof fn lemma_once(v: Value)
    requires
        one(v) == v,
        v is Missing || v is List || v is Str || v is Int || v is Real,
        number(v) matches Some(x) ==> is_kept(x),
    ensures
        ({
            let m = arithmetic(Operation::Multiply, v, Value::Int(1));
            &&& is_kept(m)
            &&& m is Missing <==> number(v) is None
            &&& number(v) matches Some(x) ==> whole(m) == whole(x)
        }),
{
    super::numbered::lemma_number_of_one(v);
    assert(one(Value::Int(1)) == Value::Int(1));
    if let Some(x) = number(v) {
        if let Value::Real(bits) = x {
            lemma_same_double(bits);
            lemma_two_grows(1074, 1074);
            assert(fraction(x).0 * 1 == fraction(x).0);
            assert(fraction(x).1 * 1 == fraction(x).1);
            let m = arithmetic(Operation::Multiply, v, Value::Int(1));
            assert(scaled(SIGN) == 0) by (compute);
            assert(scaled(0u64) == 0) by (compute);
            assert(m == Value::Real(
                if bits == SIGN {
                    0u64
                } else {
                    bits
                },
            ));
            assert(fraction(m) == fraction(x));
        }
    }
}

/// The whole number in the range, where there is one.
spec fn in_range(m: Value) -> Option<i64> {
    match whole(m) {
        Some(n) if 0 <= n < 0x20_0000_0000_0000 => Some(n as i64),
        _ => None,
    }
}

/// The text of one value, without its spaces.
#[verifier::spinoff_prover]
proof fn lemma_cut_text(v: Value)
    requires
        one(v) == v,
        v is Missing || v is List || v is Str || v is Int || v is Real,
    ensures
        v is Missing || v is List ==> cut_text(v) is Missing,
        v matches Value::Str(s) ==> cut_text(v) == Value::Str(unended(s)),
{
    hide(unended);
    if !(v is Missing) && !(v is List) {
        crate::called::lemma_has_text(v);
    }
}

/// The number that Splunk reads of a value of a field, and of another.
spec fn splunk_reads(field: bool, v: Value) -> Option<Option<Value>> {
    match v {
        Value::Str(s) if field && has_blank(s) => match unspaced(s) {
            Some(t) => Some(opentide_semantics::text::read_number(t)),
            None => None,
        },
        _ => Some(number(v)),
    }
}

/// The module reads the same.
#[verifier::spinoff_prover]
proof fn lemma_reads(v: Value)
    requires
        one(v) == v,
        v is Missing || v is List || v is Str || v is Int || v is Real,
        number(v) matches Some(x) ==> is_kept(x),
        splunk_reads(true, v) is Some,
    ensures
        ({
            let m = read_of(true, v);
            &&& is_kept(m)
            &&& whole(m) == (match splunk_reads(true, v)->0 {
                Some(x) => whole(x),
                None => None,
            })
        }),
{
    hide(whole);
    hide(is_number);
    hide(has_blank);
    hide(unspaced);
    hide(unended);
    hide(cut_text);
    hide(arithmetic);
    lemma_missing_whole();
    lemma_cut_text(v);
    lemma_once(v);
    lemma_nothing_once();
    if let Value::Str(s) = v {
        lemma_unended(s);
        if is_number(s) {
            lemma_no_blank(s);
        }
        let cut = Value::Str(unended(s));
        assert(one(cut) == cut);
        lemma_once(cut);
    }
}

proof fn lemma_nothing_once()
    ensures
        arithmetic(Operation::Multiply, Value::Missing, Value::Int(1)) is Missing,
{
    reveal_with_fuel(one, 2);
}

/// Whether a value may be a text, or several.
spec fn is_unsure(x: Val) -> bool {
    x.types.field || x.list
}

/// The operand is the one that Splunk takes.
#[verifier::spinoff_prover]
proof fn lemma_operand(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        !may_be_text(of),
        bit_held(a),
        bit_operand(a) is Some,
    ensures
        is_kept(read_of(is_unsure(of), side(a))),
        in_range(read_of(is_unsure(of), side(a))) == bit_operand(a)->0,
{
    hide(whole);
    hide(has_blank);
    hide(unspaced);
    hide(read_of);
    let (field, v) = (is_unsure(of), side(a));
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    lemma_read(of, w, at, a);
    lemma_missing_whole();
    assert(v == crate::spl::meaning::plain(a.v));
    if !(a.v is Missing) && !(a.v is List) {
        super::sides::lemma_types(of, w, at, a);
    }
    assert(v is Missing || v is List || v is Str || v is Int || v is Real);
    assert(number(v) matches Some(x) ==> is_kept(x));
    if field {
        assert(!(v is Str) || of.types.field);
        assert(splunk_reads(true, v) == bit_number(a));
        lemma_reads(v);
    } else {
        assert(read_of(false, v) == v) by {
            reveal(read_of);
        }
        assert(!(v is Str));
        assert(whole(v) == (match number(v) {
            Some(x) => whole(x),
            None => None,
        })) by {
            reveal(whole);
            super::numbered::lemma_number_of_one(v);
        }
        if v is List {
            assert(number(v) is None);
        }
    }
}

proof fn lemma_missing_whole()
    ensures
        whole(Value::Missing) is None,
{
}

// ---- Which numbers are taken
/// A number, as one that is computed.
spec fn computed(m: Value) -> Meant {
    Meant { v: m, ty: Ty::Num }
}

/// Whether it is from 0 to the greatest.
spec fn is_within(m: Value) -> bool {
    compare_holds(Sign::Ge, computed(m), computed(Value::Int(0))) && compare_holds(
        Sign::Le,
        computed(m),
        computed(Value::Int(MOST as int)),
    )
}

/// How a number stands to a whole one goes by its parts.
#[verifier::spinoff_prover]
proof fn lemma_stands(m: Value, k: int)
    requires
        is_kept(m),
        !(m is Missing),
    ensures
        ({
            let size = key(m)->Number_0;
            &&& compare_holds(Sign::Ge, computed(m), computed(Value::Int(k))) == (size >= k
                * two_to(1074))
            &&& compare_holds(Sign::Le, computed(m), computed(Value::Int(k))) == (size <= k
                * two_to(1074))
        }),
{
    reveal_with_fuel(one, 2);
}

/// So one that is taken is within, and one that is within and whole is taken.
#[verifier::spinoff_prover]
proof fn lemma_within(m: Value)
    requires
        is_kept(m),
    ensures
        whole(
            if is_within(m) {
                m
            } else {
                Value::Missing
            },
        ) == (match in_range(m) {
            Some(n) => Some(n as int),
            None => None,
        }),
{
    lemma_missing_whole();
    if !(m is Missing) {
        let scale = two_to(1074) as int;
        lemma_two_grows(1074, 1074);
        lemma_stands(m, 0);
        lemma_stands(m, MOST as int);
        super::numbered::lemma_number_of_one(m);
        if let Some(n) = whole(m) {
            let size = key(m)->Number_0;
            let (p, d) = fraction(m);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p, d);
            assert(size == n * scale) by {
                assert(p == d * n);
                assert(d * n == n * d) by (nonlinear_arith);
            }
            assert(size >= 0 * scale <==> n >= 0) by (nonlinear_arith)
                requires
                    size == n * scale,
                    scale > 0,
            ;
            let most = MOST as int;
            assert(size <= most * scale <==> n <= most) by (nonlinear_arith)
                requires
                    size == n * scale,
                    scale > 0,
            ;
        }
    }
}

/// What is taken of an operand.
spec fn taken(field: bool, v: Value) -> Value {
    let m = read_of(field, v);
    if is_within(m) {
        m
    } else {
        Value::Missing
    }
}

/// A computed number is told where its term is worth it.
proof fn lemma_computed_told(r: Val, w: World, at: Scope, m: Value)
    requires
        plainly(r.term.formal()),
        worth(w, r.term, at, m),
        r.kind is Num,
        r.types.num,
        r.whole_of is None || m == Value::Int(r.whole_of->0 as int),
        is_kept(m),
    ensures
        told_val(r, w, at, computed(m)),
{
    assert(listed(m) == seq![m]);
}

/// What the meaning gives of two that are taken.
#[verifier::spinoff_prover]
proof fn lemma_bits_given(of: Bits, args: Seq<Meant>, written: Seq<Expr>, x: Value, y: Value)
    requires
        args.len() == 2,
        bit_operand(args[0]) is Some,
        bit_operand(args[1]) is Some,
        whole(x) == (match bit_operand(args[0])->0 {
            Some(n) => Some(n as int),
            None => None,
        }),
        whole(y) == (match bit_operand(args[1])->0 {
            Some(n) => Some(n as int),
            None => None,
        }),
    ensures
        given(of.name(), args, written) matches Some(made) && is_numeric(made) && made.v
            == of.gives(x, y),
{
    hide(whole);
    hide(bit_operand);
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max" "bit_and" "bit_or" "bit_xor"];
}

} // verus!

/// The function of the bits that a name is.
#[verus_spec(r =>
    ensures
        r matches Some(it) ==> name@ == it.name(),
        r is None ==> name@ != "bit_and"@ && name@ != "bit_or"@ && name@ != "bit_xor"@,
)]
pub(super) fn bits_of(name: &str) -> Option<Bits> {
    if name == "bit_and" {
        Some(Bits::And)
    } else if name == "bit_or" {
        Some(Bits::Or)
    } else if name == "bit_xor" {
        Some(Bits::Xor)
    } else {
        None
    }
}

/// The function of two terms.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, x, y, at, a, b) ==> worth(w, r, at, of.gives(a, b)),
)]
fn joined(of: Bits, x: Term, y: Term) -> Term {
    let args = vec![x, y];
    proof_decl! { let ghost given = args@; }
    let name = match of {
        Bits::And => "bit_and",
        Bits::Or => "bit_or",
        Bits::Xor => "bit_xor",
    };
    let r = Term::call(name, args);
    proof! {
        assert(given =~= seq![x, y]);
        let f = of.function();
        assert(made_call(r, f, given)) by {
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(given), xs)) by {
                lemma_bits_read(of, each(given), t->Call_0);
            }
        }
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, x, y, at, a, b) implies worth(w, r, at, of.gives(a, b)) by {
            lemma_bits_give(w.env, of, a, b);
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, seq![a, b][i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_call_worth(w, r, f, given, at, seq![a, b], of.gives(a, b));
        }
    }
    r
}

/// Once a value.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, arithmetic(Operation::Multiply, v, Value::Int(1))),
)]
fn once(of: Term) -> Term {
    let single = whole_term(1);
    proof_decl! { let ghost one_term = single; }
    let r = work(Work::Multiply, of, single);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, arithmetic(Operation::Multiply, v, Value::Int(1))) by {
            assert(two_worth(w, of, one_term, at, v, Value::Int(1)));
            assert(worth(w, r, at, Work::Multiply.gives(v, Value::Int(1))));
        }
    }
    r
}

/// The text of a value without the spaces at its ends.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, cut_text(v)),
)]
fn unended_term(of: Term) -> Term {
    let text = as_a(of, crate::words::Kind::Str, None);
    proof_decl! { let ghost shown = text; }
    let r = without(text, " ", true, true);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, cut_text(v)) by {
            let s = as_kind(v, crate::words::Kind::Str, None);
            assert(worth(w, shown, at, s));
            assert(s is Str || s is Missing);
            assert(per_each(true, s, cut_at(true, true, " "@)) == cut_text(v)) by {
                reveal(cut_at);
            }
        }
    }
    r
}

/// The number that is read of an operand.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) ==> plainly(r.formal()) && worth(w, r, at, read_of(is_unsure(*x), side(a))),
)]
fn read_term(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost term = own; }
    if !x.types.field && !x.list {
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) implies worth(w, own, at, read_of(is_unsure(*x), side(a))) by {
                lemma_side(*x, w, at, a);
                assert(worth(w, x.term, at, a.v));
            }
        }
        return own;
    }
    let twin = own.again();
    proof_decl! { let ghost second = twin; }
    let itself = once(own);
    proof_decl! { let ghost first = itself; }
    let cut = unended_term(twin);
    proof_decl! { let ghost short = cut; }
    let trimmed = once(cut);
    proof_decl! { let ghost other = trimmed; }
    let r = first_there(itself, trimmed);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) implies worth(w, r, at, read_of(is_unsure(*x), side(a))) by {
            let v = side(a);
            lemma_side(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, term, at, v));
            assert(worth(w, second, at, v));
            assert(worth(w, short, at, cut_text(v)));
            assert(two_worth(w, first, other, at, arithmetic(Operation::Multiply, v, Value::Int(1)), arithmetic(Operation::Multiply, cut_text(v), Value::Int(1))));
        }
    }
    r
}

/// A number where it is one that is taken, and nothing elsewhere.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        plainly(of.formal()) ==> forall|w: World, at: Scope, m: Value| #[trigger] worth(w, of, at, m) && is_kept(m) ==> worth(w, r, at, if is_within(m) { m } else { Value::Missing }),
)]
fn where_taken(of: Term) -> Term {
    let copy = of.again();
    proof_decl! { let ghost twin = copy; }
    let read = Val::made(copy, Kind::Num);
    let (none, most) = (Val::whole(0), Val::whole(MOST));
    let from = weighed(Sign::Ge, &read, &none);
    proof_decl! { let ghost low = from; }
    let to = weighed(Sign::Le, &read, &most);
    proof_decl! { let ghost high = to; }
    let within = both(from, to);
    proof_decl! { let ghost when = within; }
    let r = only_where(within, of);
    proof! {
        assert forall|w: World, at: Scope, m: Value| plainly(of.formal()) && #[trigger] worth(w, of, at, m) && is_kept(m) implies worth(w, r, at, if is_within(m) { m } else { Value::Missing }) by {
            assert(worth(w, twin, at, m));
            lemma_computed_told(read, w, at, m);
            lemma_computed_told(none, w, at, Value::Int(0));
            lemma_computed_told(most, w, at, Value::Int(MOST as int));
            let (a, b, c) = (computed(m), computed(Value::Int(0)), computed(Value::Int(MOST as int)));
            assert(told_both(read, none, w, at, a, b));
            assert(told_both(read, most, w, at, a, c));
            assert(two_hold(w, low, high, at, compare_holds(Sign::Ge, a, b), compare_holds(Sign::Le, a, c)));
            assert(one_case(w, when, of, at, is_within(m), m));
        }
    }
    r
}

/// An operand.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        !may_be_text(*x) ==> forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && bit_held(a) && bit_operand(a) is Some
            ==> worth(w, r, at, taken(is_unsure(*x), side(a))),
)]
fn operand_term(x: &Val) -> Term {
    let read = read_term(x);
    proof_decl! { let ghost given = read; }
    let r = where_taken(read);
    proof! {
        if !may_be_text(*x) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && bit_held(a) && bit_operand(a) is Some
                implies worth(w, r, at, taken(is_unsure(*x), side(a))) by {
                lemma_operand(*x, w, at, a);
                assert(worth(w, given, at, read_of(is_unsure(*x), side(a))));
            }
        }
    }
    r
}

verus! {

/// What a call of these two operands is worth is what the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_bits_worth(
    me: Lowering,
    table: Table,
    of: Expr,
    how: Bits,
    args: Seq<Expr>,
    vals: (Val, Val),
    terms: (Term, Term),
    r: Val,
)
    requires
        calls_it(of, how.name(), args),
        args.len() == 2,
        super::value_said(me, table, args[0], vals.0),
        super::value_said(me, table, args[1], vals.1),
        !may_be_text(vals.0),
        !may_be_text(vals.1),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(vals.0, w, at, a) && bit_held(a) && bit_operand(a) is Some ==> worth(
                w,
                terms.0,
                at,
                taken(is_unsure(vals.0), side(a)),
            ),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(vals.1, w, at, a) && bit_held(a) && bit_operand(a) is Some ==> worth(
                w,
                terms.1,
                at,
                taken(is_unsure(vals.1), side(a)),
            ),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger]
            two_worth(w, terms.0, terms.1, at, a, b) ==> worth(w, r.term, at, how.gives(a, b)),
    ensures
        told_covered(table.layout(me.elements()), of) ==> is_worth_given(
            me,
            table,
            of,
            (how.name(), args),
            r,
        ),
{
    hide(bit_operand);
    hide(bit_held);
    hide(is_within);
    hide(whole);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, how.name(), args, 0);
        lemma_argument_taken(cols, of, how.name(), args, 1);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies ({
            let made = given(how.name(), args.map_values(|e: Expr| told_made(on, e)), args);
            made is Some && is_numeric(made->0) && plainly(r.term.formal()) && worth(
                w,
                r.term,
                at,
                made->0.v,
            )
        }) by {
            let values = args.map_values(|e: Expr| told_made(on, e));
            let (p, q) = (told_made(on, args[0]), told_made(on, args[1]));
            assert(values[0] == p && values[1] == q);
            lemma_reach_part(on, of, 0);
            lemma_reach_part(on, of, 1);
            lemma_reach_numbers(on, of);
            lemma_bits_reached(how, values, args);
            assert(told_val(vals.0, w, at, p) && told_val(vals.1, w, at, q));
            lemma_operand(vals.0, w, at, p);
            lemma_operand(vals.1, w, at, q);
            let (x, y) = (taken(is_unsure(vals.0), side(p)), taken(is_unsure(vals.1), side(q)));
            lemma_within(read_of(is_unsure(vals.0), side(p)));
            lemma_within(read_of(is_unsure(vals.1), side(q)));
            assert(two_worth(w, terms.0, terms.1, at, x, y));
            lemma_bits_given(how, values, args, x, y);
        }
    }
}

/// What the reach says of them.
#[verifier::spinoff_prover]
proof fn lemma_bits_reached(how: Bits, values: Seq<Meant>, written: Seq<Expr>)
    requires
        values.len() == 2,
        super::numbers_said::numbers_reached(how.name(), values, written),
    ensures
        bit_held(values[0]) && bit_held(values[1]),
        bit_operand(values[0]) is Some && bit_operand(values[1]) is Some,
{
    hide(bit_operand);
    hide(bit_held);
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max" "bit_and" "bit_or" "bit_xor"];
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `bit_and(x, y)` and the others.
    #[verus_spec(r =>
        requires
            calls_it(*of, how.name(), args@),
            args@.len() == 2,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn bits_call(&mut self, of: &Expr, how: Bits, args: &[Expr], table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let left = self.value(&args[0], table);
        proof_decl! { let ghost first = *self; }
        let right = self.value(&args[1], table);
        proof_decl! { let ghost second = *self; }
        // A text that is made is no number to these, and a field's is.
        self.guess_where(left.textual() || right.textual(), of);
        proof_decl! { let ghost guessed = *self; }
        let one = operand_term(&left);
        proof_decl! { let ghost one_term = one; }
        let other = operand_term(&right);
        proof_decl! { let ghost other_term = other; }
        let r = as_number(joined(how, one, other), true);
        proof! {
            second.lemma_aside_trans(first, start);
            guessed.lemma_aside_trans(second, start);
            if cut_free(guessed, start) {
                lemma_cut_free_chain(start, second, guessed);
                lemma_cut_free_chain(start, first, second);
                lemma_value_said_stays(first, start, *table, args@[1], right);
                lemma_bits_worth(start, *table, *of, how, args@, (left, right), (one_term, other_term), r);
                lemma_number_said(start, *table, *of, (how.name(), args@), r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}
