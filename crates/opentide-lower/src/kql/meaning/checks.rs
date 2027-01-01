//! The meaning at measured cases of `tests/cases/kql.json`, each named by the
//! start of its query. A lemma says what is allowed there and that a wrong
//! answer is not, so a meaning that allows everything fails here.
//!
//! `D` is the table of `tests/cases/kql.table.kql`. A lemma takes of its rows
//! only the columns it reads, and of the query only the expression. Where a row
//! of the profile says what something is, the lemma takes as given what that row
//! gives there, so it holds that the right row gets the right arguments.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::tree::{Argument, Body, Expr, Of, Says, Set, Sign, Stands};
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::calls::{
    bag, binned_back, binned_type, builtin, cut_text, dollars, first_present, json_at, member_of,
    of_weeks, parsed, steps_of, substring, typed_by,
};
#[cfg(verus_keep_ghost)]
use super::texts::{
    Looked, Member, any_folding, ascii_text, equals_member, folded_member, held, invariant_lower,
    lowered, lowered_invariant, made_small, needle_of, number_searched, of_members, of_needle,
    on_text, read_loose, set_box, spread_all, star_column, tabled_null, text_of, text_operator,
    text_test,
};
#[cfg(verus_keep_ghost)]
use super::times::{run_moved, starts_a_bin};
#[cfg(verus_keep_ghost)]
use super::values::{
    both_of, brought, by_box, by_row, compared, compared_sides, compared_to, converted, dated,
    either_revived, element, guid_like, held_as, indexed, left_as, low_bits, low_of, nearest_int,
    pair, property, read_constant, readings, real_ticks, related, revived, right_as, sum, test_of,
    text_box, text_read, ticks_of, timed_value, unlike, whole_text, written, written_text,
    year_one,
};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, call, chain, chain_type, constant, either_type, found, guessed, kept, kept_as, members,
    outside, plain, read, refused_member, result_type, shaped, test, type_of, value,
    without_point_zero,
};
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, any_of, not_of, only};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, as_truth, as_value, just, told_truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, bin, cast, is_finite};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    contains, digits_at, find, fits, fold, read_number, second, split, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, key, one, two_to, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind, WordPart};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the query
/// An expression that is this literal.
spec fn writes(e: Expr, c: Constant, ty: Type) -> bool {
    e.says matches Says::Literal(literal) && literal.value == Some((c, ty))
}

/// An expression that names this, which the query does not define.
spec fn names(e: Expr, name: Text) -> bool {
    e.says matches Says::Name(n) && n.text@ == name && n.stands is Nothing
}

/// Whether the row has a column of this name and type that holds this.
spec fn holding(q: Asked, name: Text, ty: Type, v: Value) -> bool {
    found(q.columns, name) == Some(ty) && column(Value::Map(q.row), kept_as(q.stored, name)) == v
}

/// `x op y`.
spec fn compares(e: Expr, op: Text, x: Expr, y: Expr) -> bool {
    e.says matches Says::Compare(o, a, b) && o@ == op && *a == x && *b == y && !(x.says is Star)
        && !(y.says is Star)
}

/// `x sign y`.
spec fn chains(e: Expr, x: Expr, sign: Sign, y: Expr) -> bool {
    e.says matches Says::Chain(first, rest) && *first == x && rest@.len() == 1 && rest@[0].0 == sign
        && rest@[0].1 == y
}

/// `name(of…)`, a function of KQL.
spec fn calls_of(e: Expr, name: Text, of: Seq<Expr>) -> bool {
    e.says matches Says::Call(c) && c.name@ == name && c.stands is Nothing && c.args@.len()
        == of.len() && forall|i: int| 0 <= i < of.len() ==> c.args@[i] == Argument::Of(of[i])
}

/// The operator of a comparison or a `between`.
spec fn op_of(e: Expr) -> Text {
    match e.says {
        Says::Compare(op, ..) => op@,
        Says::Between(op, ..) => op@,
        _ => Seq::empty(),
    }
}

/// What is read of by `.name`, or by `[at]`.
spec fn read_of(e: Expr) -> Expr {
    match e.says {
        Says::Member(of, _) => *of,
        Says::Index(of, _) => *of,
        _ => e,
    }
}

/// The `at` of `d[at]`.
spec fn index_of(e: Expr) -> Expr {
    match e.says {
        Says::Index(_, at) => *at,
        _ => e,
    }
}

/// The members of `x in (…)`.
spec fn listed_of(e: Expr) -> Seq<Expr> {
    match e.says {
        Says::Among(_, _, Set::Listed(of)) => of@,
        _ => Seq::empty(),
    }
}

// ------------------------------------------------------------------ what it takes
/// A column that holds no list of one comes to what it holds, and to nothing
/// else.
proof fn lemma_column(q: Asked, e: Expr, name: Text, ty: Type, v: Value)
    requires
        names(e, name),
        holding(q, name, ty, v),
        one(v) == v,
        !(v is Missing && (ty == Type::Str || ty == Type::Unknown)),
    ensures
        value(q, e) == just(v),
        type_of(q, e) == ty,
{
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(type_of, 2);
    assert(held_as(v, ty) =~= just(v)) by {
        assert forall|f: Fate<Value>| #[trigger] held_as(v, ty)(f) implies just(v)(f) by {}
        assert forall|f: Fate<Value>| #[trigger] just(v)(f) implies held_as(v, ty)(f) by {
            assert(just(v)(Ok::<Value, Stop>(v)));
        }
    }
}

/// An absent `string` column is "".
proof fn lemma_absent_string(q: Asked, e: Expr, name: Text)
    requires
        names(e, name),
        holding(q, name, Type::Str, Value::Missing),
    ensures
        value(q, e) == just(Value::Str(Seq::empty())),
        type_of(q, e) == Type::Str,
{
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(type_of, 2);
}

/// A literal comes to what it writes.
proof fn lemma_literal(q: Asked, e: Expr, c: Constant, ty: Type, v: Value)
    requires
        writes(e, c, ty),
        written(c) == Some(v),
    ensures
        value(q, e) == just(v),
        type_of(q, e) == ty,
        constant(q, e) == Some(v),
        !(e.says is Star),
{
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(type_of, 2);
}

/// A test of two values that have one outcome each is the test of those.
proof fn lemma_both(x: Value, y: Value, make: spec_fn(Value, Value) -> May)
    ensures
        both_of(just(x), just(y), make) == make(x, y),
{
    let both = both_of(just(x), just(y), make);
    assert(both =~= make(x, y)) by {
        assert forall|t: Fate<Truth>| #[trigger] make(x, y)(t) implies both(t) by {
            assert(pair(just(x), just(y), Ok::<Value, Stop>(x), Ok::<Value, Stop>(y)));
        }
    }
}

/// The names of the operators, letter by letter.
proof fn lemma_operators()
    ensures
        text_operator("=="@) is None,
        text_operator("!="@) is None,
        text_operator(">="@) is None,
        text_operator("<="@) is None,
        "=="@ != "matches regex"@,
        "!="@ != "matches regex"@,
        "!="@ != "=="@,
        ">="@ != "=="@,
        ">="@ != "!="@,
        ">="@ != "<>"@,
        "<="@ != "=="@,
        "<="@ != "!="@,
        "<="@ != "<>"@,
        ">="@ != "<"@,
        ">="@ != "<="@,
        ">="@ != ">"@,
        "<="@ != "<"@,
        "=="@ != "!="@,
        "=="@ != "<>"@,
{
    reveal_strlit("=~");
    reveal_strlit("!~");
    reveal_strlit("contains");
    reveal_strlit("like");
    reveal_strlit("!contains");
    reveal_strlit("notcontains");
    reveal_strlit("notlike");
    reveal_strlit("contains_cs");
    reveal_strlit("containscs");
    reveal_strlit("likecs");
    reveal_strlit("!contains_cs");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlikecs");
    reveal_strlit("startswith");
    reveal_strlit("!startswith");
    reveal_strlit("startswith_cs");
    reveal_strlit("!startswith_cs");
    reveal_strlit("endswith");
    reveal_strlit("!endswith");
    reveal_strlit("endswith_cs");
    reveal_strlit("!endswith_cs");
    reveal_strlit("has");
    reveal_strlit(":");
    reveal_strlit("!has");
    reveal_strlit("has_cs");
    reveal_strlit("!has_cs");
    reveal_strlit("hasprefix");
    reveal_strlit("!hasprefix");
    reveal_strlit("hasprefix_cs");
    reveal_strlit("!hasprefix_cs");
    reveal_strlit("hassuffix");
    reveal_strlit("!hassuffix");
    reveal_strlit("hassuffix_cs");
    reveal_strlit("!hassuffix_cs");
    reveal_strlit("==");
    reveal_strlit("!=");
    reveal_strlit("<>");
    reveal_strlit("<");
    reveal_strlit("<=");
    reveal_strlit(">");
    reveal_strlit(">=");
    reveal_strlit("matches regex");
    assert("=="@[0] == '=' && "=="@[1] == '=');
    assert("!="@[0] == '!' && "!="@[1] == '=');
    assert(">="@[0] == '>' && ">="@[1] == '=');
    assert("<="@[0] == '<' && "<="@[1] == '=');
    assert("=~"@[1] != "=="@[1]);
    assert("!~"@[1] != "!="@[1]);
}

/// `==` and `!=` of two whole numbers.
proof fn lemma_equal_ints(q: Asked, x: int, y: int)
    ensures
        related(q, "=="@, Value::Int(x), Value::Int(y)) == only(
            if x == y {
                Truth::True
            } else {
                Truth::False
            },
        ),
        related(q, "!="@, Value::Int(x), Value::Int(y)) == only(
            if x == y {
                Truth::False
            } else {
                Truth::True
            },
        ),
{
    lemma_operators();
    let p = two_to(1074);
    lemma_two_to(1074);
    assert(x * p == y * p <==> x == y) by (nonlinear_arith)
        requires
            p > 0,
    ;
    assert(one(Value::Int(x)) == Value::Int(x) && one(Value::Int(y)) == Value::Int(y));
    assert(key(Value::Int(x)) == opentide_semantics::value::Key::Number(x * p));
    assert(key(Value::Int(y)) == opentide_semantics::value::Key::Number(y * p));
}

proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(two_to, 2);
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// `==` of two texts is of their characters.
proof fn lemma_equal_texts(q: Asked, x: Text, y: Text)
    ensures
        related(q, "=="@, Value::Str(x), Value::Str(y)) == only(
            if x == y {
                Truth::True
            } else {
                Truth::False
            },
        ),
{
    lemma_operators();
    assert(one(Value::Str(x)) == Value::Str(x) && one(Value::Str(y)) == Value::Str(y));
}

/// `>=` and `<=` of two whole numbers.
proof fn lemma_ordered_ints(q: Asked, x: int, y: int)
    ensures
        related(q, ">="@, Value::Int(x), Value::Int(y)) == only(
            if x >= y {
                Truth::True
            } else {
                Truth::False
            },
        ),
        related(q, "<="@, Value::Int(x), Value::Int(y)) == only(
            if x <= y {
                Truth::True
            } else {
                Truth::False
            },
        ),
{
    lemma_operators();
    let p = two_to(1074);
    lemma_two_to(1074);
    assert((x * p < y * p <==> x < y) && (x * p == y * p <==> x == y)) by (nonlinear_arith)
        requires
            p > 0,
    ;
    assert(one(Value::Int(x)) == Value::Int(x) && one(Value::Int(y)) == Value::Int(y));
    assert(key(Value::Int(x)) == opentide_semantics::value::Key::Number(x * p));
    assert(key(Value::Int(y)) == opentide_semantics::value::Key::Number(y * p));
}

/// A comparison of two values of one type, or of two numbers, that have one
/// outcome each.
proof fn lemma_compared(q: Asked, op: Text, a: Value, ta: Type, b: Value, tb: Type)
    requires
        ta != Type::Dyn && ta != Type::Unknown,
        tb != Type::Dyn && tb != Type::Unknown,
        ta == tb || (super::number_type(ta) && super::number_type(tb) && !(super::whole_type(ta)
            && tb == Type::Real)),
        !super::values::by_low_bits(op, ta, tb),
    ensures
        compared(q, op, just(a), ta, just(b), tb) == related(q, op, one(a), one(b)),
{
    lemma_both(a, b, |x: Value, y: Value| related(q, op, one(x), one(y)));
}

/// A comparison of the tree is one of its two sides.
#[verifier::spinoff_prover]
proof fn lemma_compare_test(q: Asked, e: Expr, op: Text, x: Expr, y: Expr)
    requires
        compares(e, op, x, y),
        !guessed(q, x),
        text_operator(op) is None,
        op != "matches regex"@,
        !(super::values::equality(op) && type_of(q, x) == Type::Dyn && type_of(q, y) == Type::Dyn),
    ensures
        test(q, e) == compared_sides(
            q,
            op,
            value(q, x),
            type_of(q, x),
            constant(q, x),
            value(q, y),
            type_of(q, y),
            constant(q, y),
        ),
        type_of(q, x) == type_of(q, y) ==> test(q, e) == compared_to(
            q,
            op,
            value(q, x),
            type_of(q, x),
            value(q, y),
            type_of(q, y),
            constant(q, y),
        ),
{
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
    if type_of(q, x) == type_of(q, y) {
        lemma_sides_of_one_type(
            q,
            op,
            value(q, x),
            type_of(q, x),
            constant(q, x),
            value(q, y),
            constant(q, y),
        );
    }
}

/// Of two sides of one type nothing is read while translating.
proof fn lemma_sides_of_one_type(
    q: Asked,
    op: Text,
    a: Comes,
    t: Type,
    ca: Option<Value>,
    b: Comes,
    cb: Option<Value>,
)
    ensures
        compared_sides(q, op, a, t, ca, b, t, cb) == compared(q, op, a, t, b, t),
        compared_to(q, op, a, t, b, t, cb) == compared(q, op, a, t, b, t),
{
}

/// An operator on texts of the tree is one on its two sides.
proof fn lemma_text_test(q: Asked, e: Expr, op: Text, x: Expr, y: Expr)
    requires
        compares(e, op, x, y),
        text_operator(op) is Some,
        op != "matches regex"@,
    ensures
        test(q, e) == on_text(
            q,
            op,
            value(q, x),
            type_of(q, x),
            value(q, y),
            type_of(q, y),
            constant(q, y),
        ),
{
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
}

/// An operator on two strings, of a text to look for in ASCII or as written.
proof fn lemma_on_strings(q: Asked, op: Text, s: Text, v: Text, needle: Option<Value>)
    requires
        text_operator(op) matches Some((looked, cs, negated)) && (cs || (ascii_text(v)
            && needle is Some)),
    ensures
        ({
            let (looked, cs, negated) = text_operator(op)->0;
            let holds = held(
                q,
                looked,
                if cs {
                    Case::Exact
                } else {
                    Case::Ascii
                },
                s,
                v,
            );
            on_text(q, op, just(Value::Str(s)), Type::Str, just(Value::Str(v)), Type::Str, needle)
                == only(
                if holds != negated {
                    Truth::True
                } else {
                    Truth::False
                },
            )
        }),
{
    let (looked, cs, negated) = text_operator(op)->0;
    let holds = held(
        q,
        looked,
        if cs {
            Case::Exact
        } else {
            Case::Ascii
        },
        s,
        v,
    );
    lemma_both(
        Value::Str(s),
        Value::Str(v),
        |x: Value, y: Value|
            super::texts::cased(q, looked, cs, super::texts::text_of(x), super::texts::text_of(y)),
    );
    let said = if holds {
        Truth::True
    } else {
        Truth::False
    };
    assert(super::texts::of_texts(q, looked, cs, just(Value::Str(s)), just(Value::Str(v))) == only(
        said,
    ));
    if negated {
        lemma_not(said);
    }
}

/// `not` of one truth value.
proof fn lemma_not(t: Truth)
    ensures
        not_of(only(t)) == only(not(t)),
{
    assert(not_of(only(t)) =~= only(not(t))) by {
        assert(only(t)(Ok::<Truth, Stop>(t)));
    }
}

/// `all` and `any` of two parts of one outcome each.
proof fn lemma_two(a: Truth, b: Truth)
    ensures
        all_of(seq![only(a), only(b)]) == only(all(seq![a, b])),
        any_of(seq![only(a), only(b)]) == only(any(seq![a, b])),
{
    let may = seq![only(a), only(b)];
    let fates = seq![Ok::<Truth, Stop>(a), Ok::<Truth, Stop>(b)];
    assert(crate::told::exact::drawn(may, fates));
    assert forall|others: Seq<Fate<Truth>>| #[trigger]
        crate::told::exact::drawn(may, others) implies others =~= fates by {
        assert(may[0](others[0]));
        assert(may[1](others[1]));
    }
    reveal_with_fuel(each, 3);
    assert(crate::told::exact::in_order(fates) matches Ok(said) && said =~= seq![a, b]);
    assert(all_of(may) =~= only(all(seq![a, b])));
    assert(any_of(may) =~= only(any(seq![a, b])));
}

// ------------------------------------------------------------------ null and `!=`
/// `D | project i, x=n!=5`: true where `n` is null, false where it is 5.
proof fn lemma_null_differs(q: Asked, e: Expr, x: Expr, y: Expr, n: Value)
    requires
        compares(e, "!="@, x, y),
        names(x, "n"@),
        writes(y, Constant::Int(5), Type::Long),
        holding(q, "n"@, Type::Long, n),
        n == Value::Missing || n == Value::Int(5),
    ensures
        n is Missing ==> test(q, e)(Ok(Truth::True)) && !test(q, e)(Ok(Truth::False)) && !test(
            q,
            e,
        )(Ok(Truth::Unknown)),
        !(n is Missing) ==> test(q, e)(Ok(Truth::False)) && !test(q, e)(Ok(Truth::True)),
{
    lemma_operators();
    lemma_column(q, x, "n"@, Type::Long, n);
    lemma_literal(q, y, Constant::Int(5), Type::Long, Value::Int(5));
    lemma_compare_test(q, e, "!="@, x, y);
    lemma_compared(q, "!="@, n, Type::Long, Value::Int(5), Type::Long);
    lemma_equal_ints(q, 5, 5);
}

/// `D | where not(n == 9)`: a row whose `n` is null is kept, for `null == 9` is
/// false.
proof fn lemma_not_of_null(q: Asked, e: Expr, of: Expr, x: Expr, y: Expr)
    requires
        e.says matches Says::Not(call) && call.args@.len() == 1 && call.args@[0] == Argument::Of(
            of,
        ),
        compares(of, "=="@, x, y),
        names(x, "n"@),
        writes(y, Constant::Int(9), Type::Long),
        holding(q, "n"@, Type::Long, Value::Missing),
    ensures
        kept(test(q, e))(Ok(true)),
        !kept(test(q, e))(Ok(false)),
{
    lemma_operators();
    lemma_column(q, x, "n"@, Type::Long, Value::Missing);
    lemma_literal(q, y, Constant::Int(9), Type::Long, Value::Int(9));
    lemma_compare_test(q, of, "=="@, x, y);
    lemma_compared(q, "=="@, Value::Missing, Type::Long, Value::Int(9), Type::Long);
    assert(test(q, of) == only(Truth::False));
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
    lemma_not(Truth::False);
    assert(test(q, e) == only(Truth::True));
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// What a null `long` is beside `5` and beside `int(null)`.
#[verifier::spinoff_prover]
proof fn lemma_null_beside_members(q: Asked, lc: Option<Value>)
    ensures
        equals_member(
            q,
            just(Value::Missing),
            Type::Long,
            lc,
            Member { value: Value::Int(5), ty: Type::Long, written: true, tabled: false },
        ) == only(Truth::False),
        equals_member(
            q,
            just(Value::Missing),
            Type::Long,
            lc,
            Member { value: Value::Missing, ty: Type::Int, written: true, tabled: false },
        ) == only(Truth::Unknown),
{
    lemma_operators();
    lemma_compared(q, "=="@, Value::Missing, Type::Long, Value::Int(5), Type::Long);
    lemma_compared(q, "=="@, Value::Missing, Type::Long, Value::Missing, Type::Int);
    // The null `int` is also read as a `long` while translating.
    lemma_compared(q, "=="@, Value::Missing, Type::Long, Value::Missing, Type::Long);
    let null_left = just(Value::Missing);
    let five = Member { value: Value::Int(5), ty: Type::Long, written: true, tabled: false };
    let null = Member { value: Value::Missing, ty: Type::Int, written: true, tabled: false };
    assert(equals_member(q, null_left, Type::Long, lc, five) =~= only(Truth::False));
    assert(equals_member(q, null_left, Type::Long, lc, null) =~= only(Truth::Unknown));
}

/// `D | where n in (5, int(null))`: a null `n` is in no list, not even one with
/// a null, and the row is dropped.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_null_is_in_nothing(q: Asked, e: Expr, x: Expr, five: Expr, null: Expr)
    requires
        e.says matches Says::Among(op, a, Set::Listed(of)) && op@ == "in"@ && *a == x && of@.len()
            == 2 && of@[0] == five && of@[1] == null,
        names(x, "n"@),
        writes(five, Constant::Int(5), Type::Long),
        writes(null, Constant::Missing, Type::Int),
        holding(q, "n"@, Type::Long, Value::Missing),
    ensures
        kept(test(q, e))(Ok(false)),
        !kept(test(q, e))(Ok(true)),
{
    hide(equals_member);
    hide(test);
    hide(value);
    hide(constant);
    hide(type_of);
    lemma_column(q, x, "n"@, Type::Long, Value::Missing);
    lemma_literal(q, five, Constant::Int(5), Type::Long, Value::Int(5));
    lemma_literal(q, null, Constant::Missing, Type::Int, Value::Missing);
    let list = seq![
        Member { value: Value::Int(5), ty: Type::Long, written: true, tabled: false },
        Member { value: Value::Missing, ty: Type::Int, written: true, tabled: false },
    ];
    lemma_among_two(q, e, x, five, null, list);
    lemma_null_beside_members(q, constant(q, x));
    lemma_two(Truth::False, Truth::Unknown);
    assert(seq![Truth::False, Truth::Unknown].contains(Truth::Unknown)) by {
        assert(seq![Truth::False, Truth::Unknown][1] == Truth::Unknown);
    }
    assert(test(q, e) == only(Truth::Unknown));
    assert(only(Truth::Unknown)(Ok(Truth::Unknown)));
}

// ------------------------------------------------------------------ `in`, `between`
/// Two written values, neither a list, spread to the two members they are.
#[verifier::spinoff_prover]
proof fn lemma_spread_two(list: Seq<Member>, fates: Seq<Fate<Value>>, kinds: Seq<(Type, bool)>)
    requires
        list.len() == 2,
        !list[0].tabled && !list[1].tabled,
        list[0].written && list[1].written,
        !(list[0].value is List),
        !(list[1].value is List),
        fates == seq![Ok::<Value, Stop>(list[0].value), Ok::<Value, Stop>(list[1].value)],
        kinds == seq![(list[0].ty, true), (list[1].ty, true)],
    ensures
        spread_all(fates, kinds, false) matches Ok(all) && all =~= list,
{
    reveal_with_fuel(spread_all, 3);
    assert(fates.drop_last() =~= seq![fates[0]]);
    assert(kinds.drop_last() =~= seq![kinds[0]]);
    assert(fates.drop_last().drop_last() =~= Seq::<Fate<Value>>::empty());
    assert(kinds.drop_last().drop_last() =~= Seq::<(Type, bool)>::empty());
}

/// What `(a, b)` holds, where each is a constant that is no list: the two.
/// `shaped` is hidden: `value` reaches it, and it grows with each operator.
#[verifier::spinoff_prover]
proof fn lemma_two_members(q: Asked, e: Expr, x: Expr, a: Expr, b: Expr, list: Seq<Member>)
    requires
        e.says matches Says::Among(op, of_x, Set::Listed(of)) && op@ == "in"@ && *of_x == x
            && of@.len() == 2 && of@[0] == a && of@[1] == b,
        list.len() == 2,
        !list[0].tabled && !list[1].tabled,
        value(q, a) == just(list[0].value),
        value(q, b) == just(list[1].value),
        type_of(q, a) == list[0].ty,
        type_of(q, b) == list[1].ty,
        list[0].written && constant(q, a) is Some,
        list[1].written && constant(q, b) is Some,
        !(list[0].value is List),
        !(list[1].value is List),
        !(a.says is Dynamic),
        !(b.says is Dynamic),
    ensures
        members(q, e) == (|m: Fate<Seq<Member>>| m == Ok::<Seq<Member>, Stop>(list)),
{
    hide(constant);
    hide(type_of);
    hide(shaped);
    reveal_with_fuel(members, 2);
    reveal_with_fuel(super::member_values, 2);
    reveal(super::member_kinds);
    let kinds = super::member_kinds(q, e);
    let values = super::member_values(q, e);
    let fates = seq![Ok::<Value, Stop>(list[0].value), Ok::<Value, Stop>(list[1].value)];
    assert(kinds =~= seq![(list[0].ty, true), (list[1].ty, true)]);
    assert(values.len() == 2);
    assert(values[0] == value(q, a));
    assert(values[1] == value(q, b));
    assert(values =~= seq![just(list[0].value), just(list[1].value)]);
    lemma_spread_two(list, fates, kinds);
    let said = members(q, e);
    let exactly = |m: Fate<Seq<Member>>| m == Ok::<Seq<Member>, Stop>(list);
    assert(said == super::texts::listed_members(values, kinds));
    lemma_listed_members(values, kinds, fates);
    assert(said =~= exactly);
}

/// `x in (a, b)` is what `among` says of the members.
#[verifier::spinoff_prover]
proof fn lemma_among_test(q: Asked, e: Expr, x: Expr, a: Expr, b: Expr)
    requires
        e.says matches Says::Among(op, of_x, Set::Listed(listed)) && op@ == "in"@ && *of_x == x
            && listed@.len() == 2 && listed@[0] == a && listed@[1] == b,
        !(x.says is Star),
        !guessed(q, x),
        !unlike(type_of(q, x), type_of(q, a)),
        !unlike(type_of(q, x), type_of(q, b)),
    ensures
        test(q, e) == super::texts::among(
            q,
            "in"@,
            value(q, x),
            type_of(q, x),
            constant(q, x),
            members(q, e),
        ),
{
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
}

/// `in` over members of types like the left's asks only whether it equals one.
#[verifier::spinoff_prover]
proof fn lemma_among_alike(
    q: Asked,
    left: Comes,
    tl: Type,
    lc: Option<Value>,
    said: super::texts::Members,
    list: Seq<Member>,
)
    requires
        said == (|m: Fate<Seq<Member>>| m == Ok::<Seq<Member>, Stop>(list)),
        list.len() == 2,
        !unlike(tl, list[0].ty),
        !unlike(tl, list[1].ty),
    ensures
        super::texts::among(q, "in"@, left, tl, lc, said) == any_of(
            seq![equals_member(q, left, tl, lc, list[0]), equals_member(q, left, tl, lc, list[1])],
        ),
{
    hide(equals_member);
    let equal = |of: Seq<Member>|
        any_of(of.map_values(|m: Member| equals_member(q, left, tl, lc, m)));
    lemma_of_members(said, list, equal);
    assert(list.map_values(|m: Member| equals_member(q, left, tl, lc, m)) =~= seq![
        equals_member(q, left, tl, lc, list[0]),
        equals_member(q, left, tl, lc, list[1]),
    ]);
    let boxed = set_box(q, "in"@, left, tl, said);
    assert forall|t: Fate<Truth>| !#[trigger] boxed(t) by {
        assert forall|some: Seq<Member>| #[trigger] said(Ok::<Seq<Member>, Stop>(some)) implies !(
        exists|i: int| 0 <= i < some.len() && unlike(tl, #[trigger] some[i].ty)) by {
            assert(some == list);
        }
    }
    assert(super::texts::among(q, "in"@, left, tl, lc, said) =~= of_members(said, equal)) by {
        reveal_strlit("in");
    }
}

/// `x in (a, b)` of two members of one outcome each, neither a list: any of
/// the two comparisons.
#[verifier::spinoff_prover]
proof fn lemma_among_two(q: Asked, e: Expr, x: Expr, a: Expr, b: Expr, list: Seq<Member>)
    requires
        e.says matches Says::Among(op, of_x, Set::Listed(of)) && op@ == "in"@ && *of_x == x
            && of@.len() == 2 && of@[0] == a && of@[1] == b,
        !(x.says is Star),
        !guessed(q, x),
        list.len() == 2,
        !list[0].tabled && !list[1].tabled,
        value(q, a) == just(list[0].value),
        value(q, b) == just(list[1].value),
        type_of(q, a) == list[0].ty,
        type_of(q, b) == list[1].ty,
        list[0].written && constant(q, a) is Some,
        list[1].written && constant(q, b) is Some,
        !(list[0].value is List),
        !(list[1].value is List),
        !(a.says is Dynamic),
        !(b.says is Dynamic),
        !unlike(type_of(q, x), list[0].ty),
        !unlike(type_of(q, x), list[1].ty),
    ensures
        test(q, e) == any_of(
            seq![
                equals_member(q, value(q, x), type_of(q, x), constant(q, x), list[0]),
                equals_member(q, value(q, x), type_of(q, x), constant(q, x), list[1]),
            ],
        ),
{
    hide(test);
    hide(super::texts::among);
    hide(equals_member);
    hide(value);
    hide(constant);
    hide(type_of);
    hide(members);
    lemma_two_members(q, e, x, a, b, list);
    lemma_among_test(q, e, x, a, b);
    lemma_among_alike(q, value(q, x), type_of(q, x), constant(q, x), members(q, e), list);
}

/// Where each member comes to one thing, a spelt-out list is one list.
proof fn lemma_listed_members(values: Seq<Comes>, kinds: Seq<(Type, bool)>, fates: Seq<Fate<Value>>)
    requires
        values.len() == fates.len(),
        forall|i: int, f: Fate<Value>|
            0 <= i < values.len() ==> (#[trigger] values[i](f) <==> f == fates[i]),
    ensures
        super::texts::listed_members(values, kinds) == (|m: Fate<Seq<Member>>|
            m == spread_all(fates, kinds, false)),
{
    let said = super::texts::listed_members(values, kinds);
    let exactly = |m: Fate<Seq<Member>>| m == spread_all(fates, kinds, false);
    assert(said =~= exactly) by {
        assert forall|m: Fate<Seq<Member>>| #[trigger] said(m) implies exactly(m) by {
            let others = choose|others: Seq<Fate<Value>>|
                #![trigger spread_all(others, kinds, false)]
                others.len() == values.len() && (forall|i: int|
                    0 <= i < values.len() ==> (#[trigger] values[i])(others[i])) && m == spread_all(
                    others,
                    kinds,
                    false,
                );
            assert forall|i: int| 0 <= i < fates.len() implies others[i] == fates[i] by {
                assert(values[i](others[i]));
            }
            assert(others =~= fates);
        }
        assert forall|m: Fate<Seq<Member>>| #[trigger] exactly(m) implies said(m) by {
            assert forall|i: int| 0 <= i < values.len() implies (#[trigger] values[i])(
                fates[i],
            ) by {}
            assert(m == spread_all(fates, kinds, false));
        }
    }
}

proof fn lemma_of_members(
    said: super::texts::Members,
    list: Seq<Member>,
    make: spec_fn(Seq<Member>) -> May,
)
    requires
        said == (|m: Fate<Seq<Member>>| m == Ok::<Seq<Member>, Stop>(list)),
    ensures
        of_members(said, make) == make(list),
{
    assert(of_members(said, make) =~= make(list)) by {
        assert(said(Ok::<Seq<Member>, Stop>(list)));
    }
}

/// `D | project i, x=n in (5,9)`: true of 9.
proof fn lemma_in_numbers(q: Asked, e: Expr, x: Expr, five: Expr, nine: Expr)
    requires
        e.says matches Says::Among(op, a, Set::Listed(of)) && op@ == "in"@ && *a == x && of@.len()
            == 2 && of@[0] == five && of@[1] == nine,
        names(x, "n"@),
        writes(five, Constant::Int(5), Type::Long),
        writes(nine, Constant::Int(9), Type::Long),
        holding(q, "n"@, Type::Long, Value::Int(9)),
    ensures
        test(q, e)(Ok(Truth::True)),
        !test(q, e)(Ok(Truth::False)),
{
    lemma_column(q, x, "n"@, Type::Long, Value::Int(9));
    lemma_literal(q, five, Constant::Int(5), Type::Long, Value::Int(5));
    lemma_literal(q, nine, Constant::Int(9), Type::Long, Value::Int(9));
    let list = seq![
        Member { value: Value::Int(5), ty: Type::Long, written: true, tabled: false },
        Member { value: Value::Int(9), ty: Type::Long, written: true, tabled: false },
    ];
    lemma_among_two(q, e, x, five, nine, list);
    lemma_compared(q, "=="@, Value::Int(9), Type::Long, Value::Int(5), Type::Long);
    lemma_compared(q, "=="@, Value::Int(9), Type::Long, Value::Int(9), Type::Long);
    lemma_equal_ints(q, 9, 5);
    lemma_equal_ints(q, 9, 9);
    lemma_two(Truth::False, Truth::True);
    assert(seq![Truth::False, Truth::True].contains(Truth::True)) by {
        assert(seq![Truth::False, Truth::True][1] == Truth::True);
    }
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `D | project i, x=s in ("admin","")`: an absent `string` is "", and in the
/// list.
proof fn lemma_in_texts(
    q: Asked,
    e: Expr,
    x: Expr,
    admin: Expr,
    empty: Expr,
    word: Text,
    a: Constant,
    b: Constant,
)
    requires
        e.says matches Says::Among(op, of_x, Set::Listed(of)) && op@ == "in"@ && *of_x == x
            && of@.len() == 2 && of@[0] == admin && of@[1] == empty,
        names(x, "s"@),
        writes(admin, a, Type::Str),
        written(a) == Some(Value::Str(word)),
        word.len() == 5,
        writes(empty, b, Type::Str),
        written(b) == Some(Value::Str(Seq::empty())),
        holding(q, "s"@, Type::Str, Value::Missing),
    ensures
        test(q, e)(Ok(Truth::True)),
        !test(q, e)(Ok(Truth::False)),
{
    lemma_absent_string(q, x, "s"@);
    lemma_literal(q, admin, a, Type::Str, Value::Str(word));
    lemma_literal(q, empty, b, Type::Str, Value::Str(Seq::empty()));
    let none = Seq::<char>::empty();
    let list = seq![
        Member { value: Value::Str(word), ty: Type::Str, written: true, tabled: false },
        Member { value: Value::Str(none), ty: Type::Str, written: true, tabled: false },
    ];
    lemma_among_two(q, e, x, admin, empty, list);
    lemma_compared(q, "=="@, Value::Str(none), Type::Str, Value::Str(word), Type::Str);
    lemma_compared(q, "=="@, Value::Str(none), Type::Str, Value::Str(none), Type::Str);
    lemma_equal_texts(q, none, word);
    lemma_equal_texts(q, none, none);
    lemma_two(Truth::False, Truth::True);
    assert(seq![Truth::False, Truth::True].contains(Truth::True)) by {
        assert(seq![Truth::False, Truth::True][1] == Truth::True);
    }
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `x between (lo .. hi)` of a column and two literals of its type.
proof fn lemma_between_ints(q: Asked, e: Expr, x: Expr, low: Expr, high: Expr, n: Value)
    requires
        e.says matches Says::Between(op, of, lo, hi) && *of == x && *lo == low && *hi == high && (
        op@ == "between"@ || op@ == "!between"@),
        names(x, "n"@),
        writes(low, Constant::Int(0), Type::Long),
        writes(high, Constant::Int(5), Type::Long),
        holding(q, "n"@, Type::Long, n),
        one(n) == n,
    ensures
        ({
            let within = all_of(
                seq![related(q, ">="@, n, Value::Int(0)), related(q, "<="@, n, Value::Int(5))],
            );
            test(q, e) == if op_of(e) == "between"@ {
                within
            } else {
                not_of(within)
            }
        }),
{
    lemma_column(q, x, "n"@, Type::Long, n);
    lemma_literal(q, low, Constant::Int(0), Type::Long, Value::Int(0));
    lemma_literal(q, high, Constant::Int(5), Type::Long, Value::Int(5));
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
    reveal_strlit("between");
    reveal_strlit("!between");
    lemma_compared(q, ">="@, n, Type::Long, Value::Int(0), Type::Long);
    lemma_compared(q, "<="@, n, Type::Long, Value::Int(5), Type::Long);
}

/// `D | project i, x=n between (0 .. 5)`: both ends are in, -7 is not.
#[verifier::spinoff_prover]
proof fn lemma_between_ends(q: Asked, e: Expr, x: Expr, low: Expr, high: Expr, n: int)
    requires
        e.says matches Says::Between(op, of, lo, hi) && *of == x && *lo == low && *hi == high && op@
            == "between"@,
        names(x, "n"@),
        writes(low, Constant::Int(0), Type::Long),
        writes(high, Constant::Int(5), Type::Long),
        holding(q, "n"@, Type::Long, Value::Int(n)),
        n == 5 || n == -7,
    ensures
        n == 5 ==> test(q, e)(Ok(Truth::True)) && !test(q, e)(Ok(Truth::False)),
        n == -7 ==> test(q, e)(Ok(Truth::False)) && !test(q, e)(Ok(Truth::True)),
{
    hide(test);
    hide(related);
    lemma_between_ints(q, e, x, low, high, Value::Int(n));
    lemma_ordered_ints(q, n, 0);
    lemma_ordered_ints(q, n, 5);
    let (a, b) = (
        if n >= 0 {
            Truth::True
        } else {
            Truth::False
        },
        if n <= 5 {
            Truth::True
        } else {
            Truth::False
        },
    );
    lemma_two(a, b);
    if n == -7 {
        assert(seq![a, b].contains(Truth::False)) by {
            assert(seq![a, b][0] == Truth::False);
        }
    }
    assert(only(all(seq![a, b]))(Ok(all(seq![a, b]))));
}

/// `D | project i, x=n !between (0 .. 5)`: of a null unknown, as `between` is.
proof fn lemma_null_between(q: Asked, e: Expr, x: Expr, low: Expr, high: Expr)
    requires
        e.says matches Says::Between(op, of, lo, hi) && *of == x && *lo == low && *hi == high && op@
            == "!between"@,
        names(x, "n"@),
        writes(low, Constant::Int(0), Type::Long),
        writes(high, Constant::Int(5), Type::Long),
        holding(q, "n"@, Type::Long, Value::Missing),
    ensures
        test(q, e)(Ok(Truth::Unknown)),
        !test(q, e)(Ok(Truth::True)),
        !test(q, e)(Ok(Truth::False)),
{
    lemma_between_ints(q, e, x, low, high, Value::Missing);
    lemma_operators();
    reveal_strlit("between");
    reveal_strlit("!between");
    assert(related(q, ">="@, Value::Missing, Value::Int(0)) == only(Truth::Unknown));
    assert(related(q, "<="@, Value::Missing, Value::Int(5)) == only(Truth::Unknown));
    lemma_two(Truth::Unknown, Truth::Unknown);
    let both = seq![Truth::Unknown, Truth::Unknown];
    assert(both.contains(Truth::Unknown)) by {
        assert(both[0] == Truth::Unknown);
    }
    assert(all(both) == Truth::Unknown);
    lemma_not(Truth::Unknown);
    assert(only(Truth::Unknown)(Ok(Truth::Unknown)));
}

/// The operators `contains`, `contains_cs` and `startswith`.
#[verifier::spinoff_prover]
proof fn lemma_part_operators()
    ensures
        text_operator("contains"@) == Some((Looked::Contains, false, false)),
        text_operator("contains_cs"@) == Some((Looked::Contains, true, false)),
        text_operator("startswith"@) == Some((Looked::Starts, false, false)),
        "contains"@ != "matches regex"@,
        "contains_cs"@ != "matches regex"@,
        "contains_cs"@ != "contains"@,
        "startswith"@ != "matches regex"@,
{
    lemma_operators();
    reveal_strlit("contains");
    reveal_strlit("contains_cs");
    reveal_strlit("startswith");
    reveal_strlit("matches regex");
}

/// "admin" has "MIN" in any case, and not as it is written.
#[verifier::spinoff_prover]
proof fn lemma_min_in_admin(q: Asked)
    ensures
        held(q, Looked::Contains, Case::Ascii, seq!['a', 'd', 'm', 'i', 'n'], seq!['M', 'I', 'N']),
        !held(q, Looked::Contains, Case::Exact, seq!['a', 'd', 'm', 'i', 'n'], seq!['M', 'I', 'N']),
{
    let s = seq!['a', 'd', 'm', 'i', 'n'];
    let v = seq!['M', 'I', 'N'];
    assert(fold(Case::Ascii, s) =~= s);
    assert(fold(Case::Ascii, v) =~= seq!['m', 'i', 'n']);
    assert(starts(s.skip(2), seq!['m', 'i', 'n'])) by {
        assert(s.skip(2).take(3) =~= seq!['m', 'i', 'n']);
    }
    assert(contains(s, seq!['m', 'i', 'n']));
    assert(fold(Case::Exact, s) == s && fold(Case::Exact, v) == v);
    assert(!contains(s, v)) by {
        assert forall|at: int| 0 <= at <= s.len() implies !starts(#[trigger] s.skip(at), v) by {
            if at <= 2 {
                assert(s.skip(at).take(3)[0] == s[at]);
            }
        }
    }
}

// ------------------------------------------------------------------ texts
/// `D | project i, x=s contains "MIN"` is true of "admin", and
/// `x=s contains_cs "MIN"` false.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_contains_folds(q: Asked, e: Expr, x: Expr, y: Expr, c: Constant)
    requires
        compares(e, "contains"@, x, y) || compares(e, "contains_cs"@, x, y),
        names(x, "s"@),
        writes(y, c, Type::Str),
        written(c) == Some(Value::Str(seq!['M', 'I', 'N'])),
        holding(q, "s"@, Type::Str, Value::Str(seq!['a', 'd', 'm', 'i', 'n'])),
    ensures
        op_of(e) == "contains"@ ==> test(q, e)(Ok(Truth::True)) && !test(q, e)(Ok(Truth::False)),
        op_of(e) == "contains_cs"@ ==> test(q, e)(Ok(Truth::False)) && !test(q, e)(Ok(Truth::True)),
{
    hide(test);
    hide(value);
    hide(type_of);
    hide(constant);
    hide(on_text);
    hide(held);
    hide(text_operator);
    let s = seq!['a', 'd', 'm', 'i', 'n'];
    let v = seq!['M', 'I', 'N'];
    lemma_column(q, x, "s"@, Type::Str, Value::Str(s));
    lemma_literal(q, y, c, Type::Str, Value::Str(v));
    lemma_part_operators();
    lemma_min_in_admin(q);
    let op = op_of(e);
    lemma_text_test(q, e, op, x, y);
    assert(ascii_text(v));
    lemma_on_strings(q, op, s, v, constant(q, y));
    assert(only(Truth::True)(Ok(Truth::True)));
    assert(only(Truth::False)(Ok(Truth::False)));
}

/// `D | project i, x=s startswith "ad"`: true of "ADMIN-x y", in any case.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_starts_folds(q: Asked, e: Expr, x: Expr, y: Expr, c: Constant)
    requires
        compares(e, "startswith"@, x, y),
        names(x, "s"@),
        writes(y, c, Type::Str),
        written(c) == Some(Value::Str(seq!['a', 'd'])),
        holding(q, "s"@, Type::Str, Value::Str(seq!['A', 'D', 'M', 'I', 'N'])),
    ensures
        test(q, e)(Ok(Truth::True)),
        !test(q, e)(Ok(Truth::False)),
{
    hide(test);
    hide(value);
    hide(type_of);
    hide(constant);
    hide(on_text);
    hide(text_operator);
    let s = seq!['A', 'D', 'M', 'I', 'N'];
    let v = seq!['a', 'd'];
    lemma_column(q, x, "s"@, Type::Str, Value::Str(s));
    lemma_literal(q, y, c, Type::Str, Value::Str(v));
    lemma_part_operators();
    lemma_text_test(q, e, "startswith"@, x, y);
    assert(ascii_text(v));
    lemma_on_strings(q, "startswith"@, s, v, constant(q, y));
    assert(fold(Case::Ascii, s) =~= seq!['a', 'd', 'm', 'i', 'n']);
    assert(fold(Case::Ascii, v) =~= v);
    assert(starts(fold(Case::Ascii, s), v)) by {
        assert(fold(Case::Ascii, s).take(2) =~= v);
    }
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `D | project i, x=s has "x"`: an absent string has no word, and
/// `x=s !contains "min"` is true of it.
proof fn lemma_absent_string_has_nothing(q: Asked, e: Expr, x: Expr, y: Expr, c: Constant, v: Text)
    requires
        (compares(e, "has"@, x, y) && v == seq!['x']) || (compares(e, "!contains"@, x, y) && v
            == seq!['m', 'i', 'n']),
        names(x, "s"@),
        writes(y, c, Type::Str),
        written(c) == Some(Value::Str(v)),
        holding(q, "s"@, Type::Str, Value::Missing),
    ensures
        op_of(e) == "has"@ ==> test(q, e)(Ok(Truth::False)) && !test(q, e)(Ok(Truth::True)),
        op_of(e) == "!contains"@ ==> test(q, e)(Ok(Truth::True)) && !test(q, e)(Ok(Truth::False)),
{
    let s = Seq::<char>::empty();
    lemma_absent_string(q, x, "s"@);
    lemma_literal(q, y, c, Type::Str, Value::Str(v));
    lemma_operators();
    reveal_strlit("has");
    reveal_strlit("!contains");
    let op = op_of(e);
    lemma_text_test(q, e, op, x, y);
    assert(ascii_text(v));
    lemma_on_strings(q, op, s, v, constant(q, y));
    assert(fold(Case::Ascii, s) =~= s);
    assert(fold(Case::Ascii, v).len() == v.len());
    if op == "has"@ {
        assert(!opentide_semantics::text::has_word(
            q.own,
            "letters_digits"@,
            WordPart::Whole,
            s,
            fold(Case::Ascii, v),
        ));
        assert(only(Truth::False)(Ok(Truth::False)));
    } else {
        assert(!contains(s, fold(Case::Ascii, v))) by {
            assert forall|at: int| 0 <= at <= s.len() implies !starts(
                #[trigger] s.skip(at),
                fold(Case::Ascii, v),
            ) by {}
        }
        assert(only(Truth::True)(Ok(Truth::True)));
    }
}

// ------------------------------------------------------------------ texts of a `dynamic`
/// `print d=dynamic({"k":"v"}) | project … c=d.zz has "" … e=d.zz contains ""`:
/// an absent `dynamic` has no word and no part, not even the empty one.
proof fn lemma_absent_dynamic_holds_nothing(
    q: Asked,
    looked: Looked,
    right: Comes,
    needle: Option<Value>,
)
    requires
        looked is Contains || looked is Word,
    ensures
        ({
            let may = super::texts::text_test(
                q,
                looked,
                false,
                just(Value::Missing),
                Type::Dyn,
                right,
                Type::Str,
                needle,
            );
            may(Ok(Truth::False)) && !may(Ok(Truth::True))
        }),
{
    let may = super::texts::text_test(
        q,
        looked,
        false,
        just(Value::Missing),
        Type::Dyn,
        right,
        Type::Str,
        needle,
    );
    assert(just(Value::Missing)(Ok::<Value, Stop>(Value::Missing)));
    assert(one(Value::Missing) == Value::Missing);
}

/// `D | where d !has ""`: kept where `d` is absent.
proof fn lemma_absent_dynamic_lacks_the_empty_word(q: Asked, e: Expr, x: Expr, y: Expr, c: Constant)
    requires
        compares(e, "!has"@, x, y),
        names(x, "d"@),
        writes(y, c, Type::Str),
        written(c) == Some(Value::Str(Seq::empty())),
        holding(q, "d"@, Type::Dyn, Value::Missing),
    ensures
        kept(test(q, e))(Ok(true)),
        !test(q, e)(Ok(Truth::False)),
{
    lemma_column(q, x, "d"@, Type::Dyn, Value::Missing);
    lemma_literal(q, y, c, Type::Str, Value::Str(Seq::empty()));
    lemma_operators();
    reveal_strlit("!has");
    lemma_text_test(q, e, "!has"@, x, y);
    let needle = constant(q, y);
    let right = value(q, y);
    let looked = Looked::Word(WordPart::Whole);
    lemma_absent_dynamic_holds_nothing(q, looked, right, needle);
    let may = super::texts::text_test(
        q,
        looked,
        false,
        just(Value::Missing),
        Type::Dyn,
        right,
        Type::Str,
        needle,
    );
    assert(test(q, e) == not_of(may));
    assert(crate::told::exact::turned(Ok(Truth::False)) == Ok::<Truth, Stop>(Truth::True));
    assert(may(Ok(Truth::False)));
    assert(not_of(may)(Ok(Truth::True)));
    assert forall|t: Fate<Truth>| #[trigger] may(t) implies crate::told::exact::turned(t) != Ok::<
        Truth,
        Stop,
    >(Truth::False) by {}
}

/// A `dynamic` value is made a text by the row of that conversion.
proof fn lemma_loose_text(q: Asked, held: Value, n: Value)
    requires
        by_row(q, "conversion"@, "dynamic::string"@, seq![just(held)]) == just(n),
    ensures
        super::values::converted(q, just(held), Type::Dyn, Type::Str) == just(n),
{
    reveal_strlit("dynamic");
    reveal_strlit("string");
    reveal_strlit("::");
    reveal_strlit("dynamic::string");
    assert(super::values::type_name(Type::Dyn) + "::"@ + super::values::type_name(Type::Str)
        =~= "dynamic::string"@);
}

/// A `dynamic` value is made a `long` by the row of that conversion.
proof fn lemma_loose_whole(q: Asked, held: Value, n: Value)
    requires
        by_row(q, "conversion"@, "dynamic::long"@, seq![just(held)]) == just(n),
    ensures
        super::values::converted(q, just(held), Type::Dyn, Type::Long) == just(n),
{
    reveal_strlit("dynamic");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("dynamic::long");
    assert(super::values::type_name(Type::Dyn) + "::"@ + super::values::type_name(Type::Long)
        =~= "dynamic::long"@);
}

/// `D | where d.k =~ "V"` and `D | where d.k in ("v")`: the row whose `d.k` is
/// "V" is kept by the first and not by the second, which compares as written.
proof fn lemma_member_in_any_case(q: Asked, e: Expr, x: Expr, y: Expr, c: Constant, k: Value)
    requires
        compares(e, "=~"@, x, y),
        x.says matches Says::Member(d, name) && names(*d, "d"@) && name@ == "k"@,
        writes(y, c, Type::Str),
        written(c) == Some(Value::Str(seq!['v'])),
        k == Value::Str(seq!['V']),
        holding(q, "d"@, Type::Dyn, Value::Map(seq![("k"@, k)])),
        by_row(q, "conversion"@, "dynamic::string"@, seq![just(k)]) == just(k),
    ensures
        test(q, e)(Ok(Truth::True)),
        !test(q, e)(Ok(Truth::False)),
        !held(q, Looked::Equal, Case::Exact, seq!['V'], seq!['v']),
{
    lemma_member(q, x, "d"@, "k"@, Value::Map(seq![("k"@, k)]), k);
    lemma_literal(q, y, c, Type::Str, Value::Str(seq!['v']));
    lemma_operators();
    reveal_strlit("=~");
    lemma_text_test(q, e, "=~"@, x, y);
    let needle = constant(q, y);
    let v = seq!['v'];
    assert(ascii_text(v));
    lemma_loose_text(q, k, k);
    let read = super::texts::of_texts(q, Looked::Equal, false, just(k), just(Value::Str(v)));
    lemma_both(
        k,
        Value::Str(v),
        |a: Value, b: Value|
            super::texts::cased(
                q,
                Looked::Equal,
                false,
                super::texts::text_of(a),
                super::texts::text_of(b),
            ),
    );
    assert(fold(Case::Ascii, seq!['V']) =~= seq!['v']);
    assert(fold(Case::Ascii, v) =~= v);
    assert(read == only(Truth::True));
    let may = test(q, e);
    assert(may =~= only(Truth::True)) by {
        assert forall|t: Fate<Truth>| #[trigger] may(t) <==> read(t) by {
            assert(just(k)(Ok::<Value, Stop>(k)));
            assert(one(k) == k);
        }
    }
    assert(only(Truth::True)(Ok(Truth::True)));
    assert(seq!['V'][0] != seq!['v'][0]);
    assert(fold(Case::Exact, seq!['V']) == seq!['V']);
}

// ------------------------------------------------------------------ members and elements
/// A member of a column that holds a bag.
#[verifier::spinoff_prover]
proof fn lemma_member(q: Asked, e: Expr, column: Text, name: Text, bag: Value, v: Value)
    requires
        e.says matches Says::Member(d, n) && names(*d, column) && n@ == name,
        holding(q, column, Type::Dyn, bag),
        bag is Map,
        v == value_at(bag->Map_0, name),
    ensures
        value(q, e) == just(v),
        type_of(q, e) == Type::Dyn,
{
    let d = read_of(e);
    lemma_column(q, d, column, Type::Dyn, bag);
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(type_of, 2);
    reveal_with_fuel(super::written_here, 2);
    let read = readings(just(bag), Type::Dyn, false, false);
    assert(read =~= just(bag)) by {
        assert(just(bag)(Ok::<Value, Stop>(bag)));
        assert(one(bag) == bag);
    }
    lemma_mapped(bag, |u: Value| property(u, name));
}

proof fn lemma_mapped(x: Value, make: spec_fn(Value) -> Value)
    ensures
        super::values::mapped(just(x), make) == just(make(x)),
{
    lemma_bind(x, |v: Value| just(make(v)));
}

proof fn lemma_bind(x: Value, next: spec_fn(Value) -> Comes)
    ensures
        super::values::bind(just(x), next) == next(x),
{
    assert(super::values::bind(just(x), next) =~= next(x)) by {
        assert(just(x)(Ok::<Value, Stop>(x)));
    }
}

/// `D | project i, x=d.k` is "v" of `{"k":"v",…}`, and nothing else.
proof fn lemma_member_of_a_bag(q: Asked, e: Expr, bag: Value)
    requires
        e.says matches Says::Member(d, n) && names(*d, "d"@) && n@ == "k"@,
        bag == Value::Map(seq![("k"@, Value::Str(seq!['v']))]),
        holding(q, "d"@, Type::Dyn, bag),
    ensures
        value(q, e)(Ok(Value::Str(seq!['v']))),
        !value(q, e)(Ok(Value::Missing)),
{
    let r = seq![("k"@, Value::Str(seq!['v']))];
    assert(value_at(r, "k"@) == Value::Str(seq!['v'])) by {
        reveal_with_fuel(opentide_semantics::value::place, 2);
    }
    lemma_member(q, e, "d"@, "k"@, bag, Value::Str(seq!['v']));
}

/// `a[at]` of a column that holds an array of no one element, by a number.
#[verifier::spinoff_prover]
proof fn lemma_element(q: Asked, e: Expr, column: Text, items: Seq<Value>, c: Constant, n: int)
    requires
        e.says matches Says::Index(d, at) && names(*d, column) && writes(*at, c, Type::Long),
        written(c) == Some(Value::Int(n)),
        holding(q, column, Type::Dyn, Value::List(items)),
        items.len() != 1,
    ensures
        value(q, e) == just(element(Value::List(items), n)),
        type_of(q, e) == Type::Dyn,
{
    let d = read_of(e);
    let at = index_of(e);
    let v = Value::List(items);
    assert(one(v) == v);
    lemma_column(q, d, column, Type::Dyn, v);
    lemma_literal(q, at, c, Type::Long, Value::Int(n));
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(type_of, 2);
    reveal_with_fuel(super::written_here, 2);
    let listed = readings(just(v), Type::Dyn, false, true);
    assert(listed =~= just(v)) by {
        assert(just(v)(Ok::<Value, Stop>(v)));
    }
    let next = |k: Value|
        match one(k) {
            Value::Str(name) => super::values::member(just(v), Type::Dyn, false, name),
            Value::Int(n) => super::values::mapped(
                readings(just(v), Type::Dyn, false, true),
                |u: Value| element(u, n),
            ),
            Value::Bool(b) => super::values::mapped(
                readings(just(v), Type::Dyn, false, true),
                |u: Value|
                    element(
                        u,
                        if b {
                            1
                        } else {
                            0
                        },
                    ),
            ),
            _ => just(Value::Missing),
        };
    lemma_bind(Value::Int(n), next);
    lemma_bind(v, |u: Value| super::values::bind(just(Value::Int(n)), next));
    lemma_mapped(v, |u: Value| element(u, n));
    assert(value(q, e) =~= just(element(v, n)));
}

/// `print d=dynamic([1,2,3]) | project x=d[-4], y=d[-3], z=d[3], …`: -3 is the
/// first, and -4 and 3 are past the ends.
proof fn lemma_index_ends(q: Asked, e: Expr, c: Constant, n: int)
    requires
        e.says matches Says::Index(d, at) && names(*d, "d"@) && writes(*at, c, Type::Long),
        written(c) == Some(Value::Int(n)),
        holding(q, "d"@, Type::Dyn, Value::List(seq![Value::Int(1), Value::Int(2), Value::Int(3)])),
        n == -4 || n == -3 || n == 3,
    ensures
        n == -3 ==> value(q, e)(Ok(Value::Int(1))) && !value(q, e)(Ok(Value::Missing)),
        n != -3 ==> value(q, e)(Ok(Value::Missing)) && !value(q, e)(Ok(Value::Int(1))) && !value(
            q,
            e,
        )(Ok(Value::Int(3))),
{
    let items = seq![Value::Int(1), Value::Int(2), Value::Int(3)];
    lemma_element(q, e, "d"@, items, c, n);
}

/// `print d=dynamic([{"b":1},{"b":2}]) | project x=d.b, …`: a member of an array
/// of bags is null, not the members of its bags.
proof fn lemma_member_of_an_array(q: Asked, e: Expr, items: Seq<Value>)
    requires
        e.says matches Says::Member(d, n) && names(*d, "d"@) && n@ == "b"@,
        items.len() == 2,
        holding(q, "d"@, Type::Dyn, Value::List(items)),
    ensures
        value(q, e)(Ok(Value::Missing)),
        !value(q, e)(Ok(Value::Int(1))),
        !value(q, e)(Ok(Value::List(seq![Value::Int(1), Value::Int(2)]))),
{
    let d = read_of(e);
    let v = Value::List(items);
    assert(one(v) == v);
    lemma_column(q, d, "d"@, Type::Dyn, v);
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(super::written_here, 2);
    let read = readings(just(v), Type::Dyn, false, false);
    assert(read =~= just(v)) by {
        assert(just(v)(Ok::<Value, Stop>(v)));
    }
    lemma_mapped(v, |u: Value| property(u, "b"@));
}

/// `print e=dynamic({"b":3,"1":4}), i=1 | project x=e[i], …`: a bag has nothing
/// at a number, though it has a key of those digits.
proof fn lemma_bag_has_no_element(q: Asked, e: Expr, c: Constant, bag: Value)
    requires
        e.says matches Says::Index(d, at) && names(*d, "e"@) && writes(*at, c, Type::Long),
        written(c) == Some(Value::Int(1)),
        bag is Map,
        holding(q, "e"@, Type::Dyn, bag),
    ensures
        value(q, e)(Ok(Value::Missing)),
        !value(q, e)(Ok(Value::Int(4))),
{
    let d = read_of(e);
    let at = index_of(e);
    assert(one(bag) == bag);
    lemma_column(q, d, "e"@, Type::Dyn, bag);
    lemma_literal(q, at, c, Type::Long, Value::Int(1));
    reveal_with_fuel(value, 2);
    reveal_with_fuel(plain, 2);
    reveal_with_fuel(super::written_here, 2);
    let listed = readings(just(bag), Type::Dyn, false, true);
    let next = |k: Value|
        match one(k) {
            Value::Str(name) => super::values::member(just(bag), Type::Dyn, false, name),
            Value::Int(n) => super::values::mapped(
                readings(just(bag), Type::Dyn, false, true),
                |u: Value| element(u, n),
            ),
            Value::Bool(b) => super::values::mapped(
                readings(just(bag), Type::Dyn, false, true),
                |u: Value|
                    element(
                        u,
                        if b {
                            1
                        } else {
                            0
                        },
                    ),
            ),
            _ => just(Value::Missing),
        };
    lemma_bind(Value::Int(1), next);
    lemma_bind(bag, |u: Value| super::values::bind(just(Value::Int(1)), next));
    // As it stands it has no element; as a list of itself, the element 1 is
    // past its end.
    let got = super::values::mapped(listed, |u: Value| element(u, 1));
    assert(value(q, e) =~= got);
    assert(listed(Ok::<Value, Stop>(bag))) by {
        assert(just(bag)(Ok::<Value, Stop>(bag)));
    }
    assert(got(Ok::<Value, Stop>(Value::Missing))) by {
        assert(just(element(bag, 1))(Ok::<Value, Stop>(Value::Missing)));
    }
    assert(!got(Ok::<Value, Stop>(Value::Int(4)))) by {
        assert forall|f: Fate<Value>| #[trigger] listed(f) implies (match f {
            Ok(u) => element(u, 1) == Value::Missing,
            Err(_) => false,
        }) by {}
    }
}

// ------------------------------------------------------------------ chains
/// The type a chain of one sign has, and what it comes to: the sum of its two
/// sides.
proof fn lemma_chain(q: Asked, e: Expr, x: Expr, sign: Sign, y: Expr)
    requires
        chains(e, x, sign, y),
        !super::adds_whole(e),
    ensures
        value(q, e) == super::values::sum(
            q,
            sign,
            value(q, x),
            type_of(q, x),
            value(q, y),
            type_of(q, y),
            constant(q, y),
        ),
        type_of(q, e) == super::result_type(sign, type_of(q, x), type_of(q, y)),
{
    assert(!super::is_test(e));
    assert(value(q, e) == plain(q, e));
    if let Says::Chain(first, rest) = e.says {
        assert(plain(q, e) == chain(q, e, 1));
        assert(chain(q, e, 0) == value(q, *first));
        assert(chain_type(q, e, 0) == type_of(q, *first));
        assert(type_of(q, e) == chain_type(q, e, 1));
    }
}

/// Whether a value has no room problem in a sum of two: no whole number, or
/// one far from 64 bits.
spec fn small(v: Value) -> bool {
    v is Int ==> -0x4000_0000_0000_0000 < v->Int_0 < 0x4000_0000_0000_0000
}

/// `x + y`: the sum, or what [`long_sum`](super::long_sum) allows.
proof fn lemma_sum_of_two(q: Asked, e: Expr, x: Expr, y: Expr)
    requires
        chains(e, x, Sign::Plus, y),
    ensures
        value(q, e) == super::values::either(
            super::values::sum(
                q,
                Sign::Plus,
                value(q, x),
                type_of(q, x),
                value(q, y),
                type_of(q, y),
                constant(q, y),
            ),
            super::long_sum(q, e),
        ),
        type_of(q, e) == super::result_type(Sign::Plus, type_of(q, x), type_of(q, y)),
{
    assert(!super::is_test(e));
    assert(value(q, e) == plain(q, e));
    if let Says::Chain(first, rest) = e.says {
        assert(super::adds_whole(e));
        assert(plain(q, e) == super::values::either(chain(q, e, 1), super::long_sum(q, e)));
        assert(chain(q, e, 0) == value(q, *first));
        assert(chain_type(q, e, 0) == type_of(q, *first));
        assert(type_of(q, e) == chain_type(q, e, 1));
    }
}

/// Of two values that are no whole numbers, or far from 64 bits, no run of
/// terms leaves 64 bits: the sum has no other outcome.
proof fn lemma_no_long_sum(q: Asked, e: Expr, x: Expr, y: Expr, a: Value, b: Value, f: Fate<Value>)
    requires
        chains(e, x, Sign::Plus, y),
        value(q, x) == just(a),
        value(q, y) == just(b),
        small(a),
        small(b),
    ensures
        !super::long_sum(q, e)(f),
{
    reveal_with_fuel(super::run_sum, 3);
    if super::long_sum(q, e)(f) {
        let vs = choose|vs: Seq<int>| #[trigger]
            super::overflows(q, e, vs) && (f == Ok::<Value, Stop>(Value::Missing) || f == Ok::<
                Value,
                Stop,
            >(
                Value::Int(
                    super::wrapped_long(super::run_sum(super::signed(e, vs), 0, vs.len() as int)),
                ),
            ));
        if let Says::Chain(first, rest) = e.says {
            assert(value(q, *first)(Ok(Value::Int(vs[0]))));
            assert(a == Value::Int(vs[0]));
            assert(value(q, rest@[0].1)(Ok(Value::Int(vs[1]))));
            assert(b == Value::Int(vs[1]));
            let terms = super::signed(e, vs);
            assert(terms =~= seq![vs[0], vs[1]]);
            let (i, j) = choose|i: int, j: int|
                0 <= i < j <= vs.len() && #[trigger] super::past_64_bits(
                    super::run_sum(super::signed(e, vs), i, j),
                );
        }
    }
}

/// `D | project i, x=n+1`, `x=g+g` and `x=t+1h`: two sides of types that are
/// not loose go to the row of the sign as they are, a `long`, a `timespan`
/// and a `datetime` alike, and the result has the type KQL gives it.
proof fn lemma_adds(
    q: Asked,
    e: Expr,
    x: Expr,
    y: Expr,
    a: Value,
    ta: Type,
    b: Value,
    tb: Type,
    v: Value,
)
    requires
        chains(e, x, Sign::Plus, y),
        value(q, x) == just(a),
        value(q, y) == just(b),
        type_of(q, x) == ta,
        type_of(q, y) == tb,
        (ta == Type::Long && tb == Type::Long) || (ta == Type::Span && tb == Type::Span) || (ta
            == Type::Time && tb == Type::Span),
        by_row(q, "arithmetic"@, "add"@, seq![just(a), just(b)]) == just(v),
        small(a),
        small(b),
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
        type_of(q, e) == ta,
{
    lemma_sum_of_two(q, e, x, y);
    assert forall|f: Fate<Value>| !#[trigger] super::long_sum(q, e)(f) by {
        lemma_no_long_sum(q, e, x, y, a, b, f);
    }
    assert(just(v)(Ok::<Value, Stop>(v)));
}

/// `D | project i, x=d.n+1`: beside a `long` a `dynamic` is read as a `long`
/// first, by the row of that conversion, and the sum is of what it gives.
proof fn lemma_loose_side_is_converted(
    q: Asked,
    e: Expr,
    x: Expr,
    y: Expr,
    held: Value,
    n: Value,
    v: Value,
)
    requires
        chains(e, x, Sign::Plus, y),
        value(q, x) == just(held),
        type_of(q, x) == Type::Dyn,
        value(q, y) == just(Value::Int(1)),
        type_of(q, y) == Type::Long,
        by_row(q, "conversion"@, "dynamic::long"@, seq![just(held)]) == just(n),
        by_row(q, "arithmetic"@, "add"@, seq![just(n), just(Value::Int(1))]) == just(v),
        small(held),
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
        type_of(q, e) == Type::Long,
{
    lemma_sum_of_two(q, e, x, y);
    assert forall|f: Fate<Value>| !#[trigger] super::long_sum(q, e)(f) by {
        lemma_no_long_sum(q, e, x, y, held, Value::Int(1), f);
    }
    lemma_loose_whole(q, held, n);
    assert(just(v)(Ok::<Value, Stop>(v)));
}

/// `print x=5/2, y=-5/2, z=5.0/2`: of two whole numbers the row is that of
/// whole division, of a `real` by a written 2 that of a divisor that is not 0.
proof fn lemma_divides(
    q: Asked,
    e: Expr,
    x: Expr,
    y: Expr,
    a: Value,
    ta: Type,
    c: Constant,
    v: Value,
)
    requires
        chains(e, x, Sign::Over, y),
        value(q, x) == just(a),
        type_of(q, x) == ta,
        ta == Type::Long || ta == Type::Real,
        writes(y, c, Type::Long),
        written(c) == Some(Value::Int(2)),
        by_row(
            q,
            "arithmetic"@,
            if ta == Type::Long {
                "divide::long"@
            } else {
                "divide::real::constant"@
            },
            seq![just(a), just(Value::Int(2))],
        ) == just(v),
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
        type_of(q, e) == ta,
{
    assert(!super::adds_whole(e));
    lemma_chain(q, e, x, Sign::Over, y);
    lemma_literal(q, y, c, Type::Long, Value::Int(2));
    assert(value(q, e) == just(v));
    assert(just(v)(Ok::<Value, Stop>(v)));
}

// ------------------------------------------------------------------ calls
/// The arguments of a call.
spec fn args_of(e: Expr) -> Seq<Argument> {
    match e.says {
        Says::Call(c) => c.args@,
        _ => Seq::empty(),
    }
}

/// The functions these lemmas call are no aggregate and read no other row.
proof fn lemma_not_special(name: Text)
    requires
        name == "tostring"@ || name == "tolong"@ || name == "isnull"@ || name == "isnotnull"@
            || name == "isempty"@ || name == "iff"@ || name == "coalesce"@,
    ensures
        !super::calls::is_window(name),
        !super::tables::grouped::is_aggregate(name),
{
    reveal(super::tables::grouped::is_aggregate);
    reveal(super::tables::grouped::boxed_aggregate);
    reveal_strlit("any");
    reveal_strlit("anyif");
    reveal_strlit("arg_max");
    reveal_strlit("arg_min");
    reveal_strlit("argmax");
    reveal_strlit("argmin");
    reveal_strlit("avg");
    reveal_strlit("avgif");
    reveal_strlit("binary_all_and");
    reveal_strlit("binary_all_or");
    reveal_strlit("binary_all_xor");
    reveal_strlit("buildschema");
    reveal_strlit("coalesce");
    reveal_strlit("count");
    reveal_strlit("count_distinct");
    reveal_strlit("count_distinctif");
    reveal_strlit("countif");
    reveal_strlit("covariance");
    reveal_strlit("covarianceif");
    reveal_strlit("covariancep");
    reveal_strlit("covariancepif");
    reveal_strlit("dcount");
    reveal_strlit("dcountif");
    reveal_strlit("hll");
    reveal_strlit("hll_if");
    reveal_strlit("hll_merge");
    reveal_strlit("iff");
    reveal_strlit("isempty");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("make_bag");
    reveal_strlit("make_bag_if");
    reveal_strlit("make_list");
    reveal_strlit("make_list_if");
    reveal_strlit("make_list_with_nulls");
    reveal_strlit("make_set");
    reveal_strlit("make_set_if");
    reveal_strlit("makelist");
    reveal_strlit("makeset");
    reveal_strlit("max");
    reveal_strlit("maxif");
    reveal_strlit("min");
    reveal_strlit("minif");
    reveal_strlit("next");
    reveal_strlit("percentile");
    reveal_strlit("percentiles");
    reveal_strlit("percentiles_array");
    reveal_strlit("percentilesw");
    reveal_strlit("percentilesw_array");
    reveal_strlit("percentilew");
    reveal_strlit("prev");
    reveal_strlit("row_cumsum");
    reveal_strlit("row_number");
    reveal_strlit("stdev");
    reveal_strlit("stdevif");
    reveal_strlit("stdevp");
    reveal_strlit("sum");
    reveal_strlit("sumif");
    reveal_strlit("take_any");
    reveal_strlit("take_anyif");
    reveal_strlit("tdigest");
    reveal_strlit("tdigest_merge");
    reveal_strlit("tolong");
    reveal_strlit("tostring");
    reveal_strlit("variance");
    reveal_strlit("varianceif");
    reveal_strlit("variancep");
    reveal_strlit("variancepif");
}

/// A call of a function of KQL is that function of what its arguments come to.
#[verifier::spinoff_prover]
proof fn lemma_builtin(
    q: Asked,
    e: Expr,
    name: Text,
    of: Seq<Expr>,
    values: Seq<Comes>,
    types: Seq<Type>,
)
    requires
        calls_of(e, name, of),
        !super::calls::is_parse_json(name),
        !super::calls::is_window(name),
        !super::tables::grouped::is_aggregate(name),
        name != "tostring"@ || of.len() != 1 || !(of[0].says is Call),
        values.len() == of.len(),
        types.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] value(q, of[i]) == values[i],
        forall|i: int| 0 <= i < of.len() ==> #[trigger] type_of(q, of[i]) == types[i],
    ensures
        value(q, e) == builtin(
            q,
            name,
            values,
            types,
            Seq::new(of.len(), |i: int| constant(q, of[i])),
            Seq::new(of.len(), |i: int| super::written_here(q, of[i])),
            typed_by(args_of(e)),
        ),
{
    reveal(super::constant_argument);
    reveal(super::written_argument);
    assert(!super::is_test(e));
    assert(value(q, e) == plain(q, e));
    assert(plain(q, e) == call(q, e));
    if let Says::Call(c) = e.says {
        let n = c.args@.len();
        assert(super::own_function(c) is None);
        assert(super::calls::all_values(c.args@)) by {
            assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] c.args@[i] is Of by {
                assert(c.args@[i] == Argument::Of(of[i]));
            }
        }
        let args = super::arguments(q, e);
        let kinds = super::argument_types(q, e);
        let consts = super::constants(q, c);
        let written = super::writtens(q, c);
        assert(args =~= values) by {
            assert forall|i: int| 0 <= i < n implies args[i] == values[i] by {
                assert(c.args@[i] == Argument::Of(of[i]));
                assert(value(q, of[i]) == values[i]);
            }
        }
        assert(kinds =~= types) by {
            assert forall|i: int| 0 <= i < n implies kinds[i] == types[i] by {
                assert(c.args@[i] == Argument::Of(of[i]));
                assert(type_of(q, of[i]) == types[i]);
            }
        }
        assert(consts =~= Seq::new(of.len(), |i: int| constant(q, of[i]))) by {
            assert forall|i: int| 0 <= i < n implies consts[i] == constant(q, of[i]) by {
                assert(c.args@[i] == Argument::Of(of[i]));
            }
        }
        assert(written =~= Seq::new(of.len(), |i: int| super::written_here(q, of[i]))) by {
            assert forall|i: int| 0 <= i < n implies written[i] == super::written_here(
                q,
                of[i],
            ) by {
                assert(c.args@[i] == Argument::Of(of[i]));
            }
        }
    }
}

/// The names of the functions these lemmas call, against those asked before
/// them.
proof fn lemma_names()
    ensures
        super::calls::conversion_target("tostring"@) == Some(Type::Str),
        super::calls::conversion_target("tolong"@) == Some(Type::Long),
        "tostring"@ != "todecimal"@,
        "tolong"@ != "todecimal"@,
        !super::calls::is_parse_json("tostring"@),
        !super::calls::is_parse_json("tolong"@),
        "isnull"@ != "abs"@,
        "isnotnull"@ != "abs"@,
        "isempty"@ != "abs"@,
        "iff"@ != "abs"@,
        "case"@ != "abs"@,
        "coalesce"@ != "abs"@,
        super::calls::conversion_target("isnull"@) is None,
        !super::calls::is_parse_json("isnull"@),
        super::calls::conversion_target("isnotnull"@) is None,
        !super::calls::is_parse_json("isnotnull"@),
        "isnotnull"@ != "isnull"@,
        super::calls::conversion_target("isempty"@) is None,
        !super::calls::is_parse_json("isempty"@),
        "isempty"@ != "isnull"@,
        "isempty"@ != "isnotnull"@,
        "isempty"@ != "notnull"@,
        super::calls::conversion_target("iff"@) is None,
        !super::calls::is_parse_json("iff"@),
        "iff"@ != "isnull"@,
        "iff"@ != "isnotnull"@,
        "iff"@ != "notnull"@,
        "iff"@ != "isempty"@,
        "iff"@ != "isnotempty"@,
        "iff"@ != "notempty"@,
        "iff"@ != "not"@,
        super::calls::conversion_target("case"@) is None,
        !super::calls::is_parse_json("case"@),
        "case"@ != "isnull"@,
        "case"@ != "isnotnull"@,
        "case"@ != "notnull"@,
        "case"@ != "isempty"@,
        "case"@ != "isnotempty"@,
        "case"@ != "notempty"@,
        "case"@ != "not"@,
        "case"@ != "iff"@,
        "case"@ != "iif"@,
        super::calls::conversion_target("coalesce"@) is None,
        !super::calls::is_parse_json("coalesce"@),
        "coalesce"@ != "isnull"@,
        "coalesce"@ != "isnotnull"@,
        "coalesce"@ != "notnull"@,
        "coalesce"@ != "isempty"@,
        "coalesce"@ != "isnotempty"@,
        "coalesce"@ != "notempty"@,
        "coalesce"@ != "not"@,
        "coalesce"@ != "iff"@,
        "coalesce"@ != "iif"@,
        "coalesce"@ != "case"@,
{
    reveal_strlit("abs");
    reveal_strlit("tostring");
    reveal_strlit("toint");
    reveal_strlit("tolong");
    reveal_strlit("toreal");
    reveal_strlit("todouble");
    reveal_strlit("todecimal");
    reveal_strlit("tobool");
    reveal_strlit("toboolean");
    reveal_strlit("todatetime");
    reveal_strlit("totimespan");
    reveal_strlit("totime");
    reveal_strlit("toguid");
    reveal_strlit("parse_json");
    reveal_strlit("todynamic");
    reveal_strlit("parsejson");
    reveal_strlit("isnull");
    reveal_strlit("isnotnull");
    reveal_strlit("notnull");
    reveal_strlit("isempty");
    reveal_strlit("isnotempty");
    reveal_strlit("notempty");
    reveal_strlit("not");
    reveal_strlit("iff");
    reveal_strlit("iif");
    reveal_strlit("case");
    reveal_strlit("coalesce");
    // Names of one length differ at a letter.
    assert("tostring"@[2] == 's' && "todouble"@[2] == 'd' && "coalesce"@[0] == 'c');
    assert("tolong"@[2] == 'l' && "toreal"@[2] == 'r' && "tobool"@[2] == 'b' && "toguid"@[2] == 'g'
        && "totime"@[2] == 't');
    assert("isnull"@[0] == 'i' && "tolong"@[0] == 't' && "toreal"@[0] == 't' && "tobool"@[0] == 't'
        && "toguid"@[0] == 't' && "totime"@[0] == 't');
    assert("isnotnull"@[0] == 'i' && "todecimal"@[0] == 't' && "toboolean"@[0] == 't'
        && "todynamic"@[0] == 't' && "parsejson"@[0] == 'p');
    assert("isempty"@[0] == 'i' && "notnull"@[0] == 'n' && "iff"@[1] == 'f' && "iif"@[1] == 'i');
    assert("iff"@[0] == 'i' && "not"@[0] == 'n' && "case"@[0] == 'c');
}

/// `tostring(a)` and `tolong(a)` of a computed `a` are its conversion.
#[verifier::spinoff_prover]
proof fn lemma_to_built(
    q: Asked,
    name: Text,
    a: Comes,
    from: Type,
    stated: bool,
    typed: Option<Type>,
)
    requires
        name == "tostring"@ || name == "tolong"@,
    ensures
        builtin(q, name, seq![a], seq![from], seq![None::<Value>], seq![stated], typed)
            == converted(
            q,
            a,
            from,
            if name == "tostring"@ {
                Type::Str
            } else {
                Type::Long
            },
        ),
{
    lemma_names();
}

/// The conversion of a `real` to a `long`, and of a `long` to a `string`, is
/// the row's.
#[verifier::spinoff_prover]
proof fn lemma_converted_by_row(q: Asked, a: Comes, to_long: bool, v: Value)
    requires
        by_row(
            q,
            "conversion"@,
            if to_long {
                "real::long"@
            } else {
                "long::string"@
            },
            seq![a],
        ) == just(v),
    ensures
        converted(
            q,
            a,
            if to_long {
                Type::Real
            } else {
                Type::Long
            },
            if to_long {
                Type::Long
            } else {
                Type::Str
            },
        ) == just(v),
{
    reveal_strlit("string");
    reveal_strlit("long");
    reveal_strlit("real");
    reveal_strlit("::");
    reveal_strlit("long::string");
    reveal_strlit("real::long");
    assert(super::values::type_name(Type::Long) + "::"@ + super::values::type_name(Type::Str)
        =~= "long::string"@);
    assert(super::values::type_name(Type::Real) + "::"@ + super::values::type_name(Type::Long)
        =~= "real::long"@);
}

/// `D | project i, x=tostring(n)` and `x=tolong(r)`: a conversion gives its
/// argument to the row from the argument's type to its own.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_to_converts(q: Asked, e: Expr, of: Expr, held: Value, v: Value, to_long: bool)
    requires
        calls_of(
            e,
            if to_long {
                "tolong"@
            } else {
                "tostring"@
            },
            seq![of],
        ),
        value(q, of) == just(held),
        !(of.says is Call),
        constant(q, of) is None,
        type_of(q, of) == (if to_long {
            Type::Real
        } else {
            Type::Long
        }),
        by_row(
            q,
            "conversion"@,
            if to_long {
                "real::long"@
            } else {
                "long::string"@
            },
            seq![just(held)],
        ) == just(v),
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
{
    hide(converted);
    hide(by_row);
    hide(builtin);
    lemma_names();
    let name = if to_long {
        "tolong"@
    } else {
        "tostring"@
    };
    let ty = type_of(q, of);
    lemma_not_special(name);
    lemma_builtin(q, e, name, seq![of], seq![just(held)], seq![ty]);
    lemma_to_built(q, name, just(held), ty, super::written_here(q, of), typed_by(args_of(e)));
    assert(Seq::new(1, |i: int| constant(q, seq![of][i])) =~= seq![None::<Value>]);
    assert(Seq::new(1, |i: int| super::written_here(q, seq![of][i])) =~= seq![
        super::written_here(q, of),
    ]);
    lemma_converted_by_row(q, just(held), to_long, v);
    assert(value(q, e) == just(v));
    assert(just(v)(Ok::<Value, Stop>(v)));
}

/// A `bool` is what it is as a test.
proof fn lemma_as_test(v: Value)
    requires
        v is Bool,
    ensures
        super::calls::as_test(just(v)) == just(v),
{
    let may = super::calls::as_test(just(v));
    assert(may =~= just(v)) by {
        let f: Fate<Value> = Ok(v);
        let t = as_truth(f);
        assert(as_value(t) == f);
        assert(told_truth(just(v))(t)) by {
            assert(just(v)(f));
        }
        assert(may(f));
    }
}

/// `D | project i, x=isnull(s)` is answered by the row for a `string`, and
/// `x=isnull(n)` by the row for any other type.
proof fn lemma_isnull_by_type(q: Asked, e: Expr, of: Expr, held: Value, ty: Type, v: Value)
    requires
        calls_of(e, "isnull"@, seq![of]),
        value(q, of) == just(held),
        type_of(q, of) == ty,
        ty == Type::Str || ty == Type::Long,
        by_row(
            q,
            "conversion"@,
            if ty == Type::Str {
                "isnull::string"@
            } else {
                "isnull::other"@
            },
            if ty == Type::Str {
                Seq::empty()
            } else {
                seq![just(held)]
            },
        ) == just(v),
        v is Bool,
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
{
    lemma_names();
    lemma_not_special("isnull"@);
    lemma_builtin(q, e, "isnull"@, seq![of], seq![just(held)], seq![ty]);
    lemma_as_test(v);
    assert(value(q, e) == just(v));
    assert(just(v)(Ok::<Value, Stop>(v)));
}

/// `D | project i, x=isnotnull(t)`: the row of `isnull`, denied.
proof fn lemma_isnotnull_denies(q: Asked, e: Expr, of: Expr, held: Value, null: bool)
    requires
        calls_of(e, "isnotnull"@, seq![of]),
        value(q, of) == just(held),
        type_of(q, of) == Type::Time,
        by_row(q, "conversion"@, "isnull::other"@, seq![just(held)]) == just(Value::Bool(null)),
    ensures
        value(q, e)(Ok(Value::Bool(!null))),
        !value(q, e)(Ok(Value::Bool(null))),
{
    lemma_names();
    lemma_not_special("isnotnull"@);
    lemma_builtin(q, e, "isnotnull"@, seq![of], seq![just(held)], seq![Type::Time]);
    lemma_as_test(Value::Bool(null));
    lemma_mapped(Value::Bool(null), |v: Value| super::calls::denied(v));
    assert(value(q, e) == just(Value::Bool(!null)));
    assert(just(Value::Bool(!null))(Ok::<Value, Stop>(Value::Bool(!null))));
}

/// `D | project i, x=isempty(d)`: a `dynamic` has a row of its own.
proof fn lemma_isempty_of_dynamic(q: Asked, e: Expr, of: Expr, held: Value, v: Value)
    requires
        calls_of(e, "isempty"@, seq![of]),
        value(q, of) == just(held),
        type_of(q, of) == Type::Dyn,
        by_row(q, "conversion"@, "isempty::dynamic"@, seq![just(held)]) == just(v),
        v is Bool,
    ensures
        value(q, e)(Ok(v)),
        forall|other: Value| other != v ==> !#[trigger] value(q, e)(Ok(other)),
{
    lemma_names();
    lemma_not_special("isempty"@);
    lemma_builtin(q, e, "isempty"@, seq![of], seq![just(held)], seq![Type::Dyn]);
    lemma_as_test(v);
    assert(value(q, e) == just(v));
    assert(just(v)(Ok::<Value, Stop>(v)));
}

/// `iff` is `case` of its three arguments, at the type of the last two.
#[verifier::spinoff_prover]
proof fn lemma_iff_built(
    q: Asked,
    values: Seq<Comes>,
    ty: Type,
    consts: Seq<Option<Value>>,
    stated: Seq<bool>,
    typed: Option<Type>,
)
    requires
        values.len() == 3,
    ensures
        builtin(q, "iff"@, values, seq![Type::Bool, ty, ty], consts, stated, typed)
            == super::calls::case_from(q, values, seq![Type::Bool, ty, ty], ty, 0),
{
    lemma_names();
}

/// `D | project i, x=iff(n>1,"a","b")`, `D | project i, x=iff(isnull(b),1,2)`
/// and `z=iff(true,1,2)`: the second argument where the first is true, else the
/// third, so also where it is null.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_iff(
    q: Asked,
    e: Expr,
    c: Expr,
    x: Expr,
    y: Expr,
    held: Value,
    a: Value,
    b: Value,
    ty: Type,
)
    requires
        calls_of(e, "iff"@, seq![c, x, y]),
        value(q, c) == just(held),
        type_of(q, c) == Type::Bool,
        value(q, x) == just(a),
        value(q, y) == just(b),
        type_of(q, x) == ty,
        type_of(q, y) == ty,
        held == Value::Bool(true) || held == Value::Bool(false) || held == Value::Missing,
        a != b,
    ensures
        held == Value::Bool(true) ==> value(q, e)(Ok(a)) && !value(q, e)(Ok(b)),
        held != Value::Bool(true) ==> value(q, e)(Ok(b)) && !value(q, e)(Ok(a)),
{
    hide(builtin);
    hide(value);
    hide(test);
    hide(type_of);
    lemma_names();
    let values = seq![just(held), just(a), just(b)];
    let types = seq![Type::Bool, ty, ty];
    lemma_not_special("iff"@);
    lemma_builtin(q, e, "iff"@, seq![c, x, y], values, types);
    lemma_iff_built(
        q,
        values,
        ty,
        Seq::new(3, |i: int| constant(q, seq![c, x, y][i])),
        Seq::new(3, |i: int| super::written_here(q, seq![c, x, y][i])),
        typed_by(args_of(e)),
    );
    let rest = super::calls::case_from(q, values, types, ty, 2);
    assert(rest == just(b)) by {
        reveal_with_fuel(super::calls::case_from, 2);
    }
    let next = |v: Value|
        if super::calls::is_true(v) {
            just(a)
        } else {
            rest
        };
    lemma_bind(held, next);
    assert(one(held) == held);
    reveal_with_fuel(super::calls::case_from, 2);
    assert(value(q, e) == next(held));
    assert(just(a)(Ok::<Value, Stop>(a)));
    assert(just(b)(Ok::<Value, Stop>(b)));
}

/// What a test comes to as a value, where it has one outcome: unknown is null.
proof fn lemma_told_value(q: Asked, e: Expr, t: Truth)
    requires
        super::is_test(e),
        test(q, e) == only(t),
    ensures
        value(q, e) == just(
            match t {
                Truth::True => Value::Bool(true),
                Truth::False => Value::Bool(false),
                Truth::Unknown => Value::Missing,
            },
        ),
{
    reveal_with_fuel(value, 2);
    reveal_with_fuel(test, 2);
    let v = match t {
        Truth::True => Value::Bool(true),
        Truth::False => Value::Bool(false),
        Truth::Unknown => Value::Missing,
    };
    assert(value(q, e) =~= just(v)) by {
        assert(only(t)(Ok::<Truth, Stop>(t)));
    }
}

/// `D | project i, x=iff(n>1,"a","b")` on the row whose `n` is null: the
/// condition is null there, which is not true.
proof fn lemma_iff_of_a_null_test(
    q: Asked,
    e: Expr,
    c: Expr,
    n: Expr,
    one_of: Expr,
    x: Expr,
    y: Expr,
    a: Value,
    b: Value,
)
    requires
        calls_of(e, "iff"@, seq![c, x, y]),
        compares(c, ">"@, n, one_of),
        !guessed(q, n),
        value(q, n) == just(Value::Missing),
        type_of(q, n) == Type::Long,
        value(q, one_of) == just(Value::Int(1)),
        type_of(q, one_of) == Type::Long,
        type_of(q, c) == Type::Bool,
        value(q, x) == just(a),
        value(q, y) == just(b),
        type_of(q, x) == Type::Str,
        type_of(q, y) == Type::Str,
        a != b,
    ensures
        value(q, e)(Ok(b)),
        !value(q, e)(Ok(a)),
{
    lemma_greater_names();
    lemma_compare_test(q, c, ">"@, n, one_of);
    lemma_compared(q, ">"@, Value::Missing, Type::Long, Value::Int(1), Type::Long);
    assert(related(q, ">"@, Value::Missing, Value::Int(1)) == only(Truth::Unknown));
    lemma_told_value(q, c, Truth::Unknown);
    lemma_iff(q, e, c, x, y, Value::Missing, a, b, Type::Str);
}

proof fn lemma_greater_names()
    ensures
        text_operator(">"@) is None,
        ">"@ != "matches regex"@,
        ">"@ != "=="@,
        ">"@ != "!="@,
        ">"@ != "<>"@,
        ">"@ != "<"@,
        ">"@ != "<="@,
{
    lemma_operators();
    reveal_strlit(">");
    reveal_strlit("<");
    assert(">"@[0] == '>' && "<"@[0] == '<' && ":"@[0] == ':') by {
        reveal_strlit(":");
    }
}

/// The type of `coalesce` of two `long`s, whatever its first constant.
#[verifier::spinoff_prover]
proof fn lemma_coalesce_type_of(q: Asked, first: Option<Value>, typed: Option<Type>)
    ensures
        super::calls::builtin_type(
            q.rows,
            "coalesce"@,
            seq![Type::Long, Type::Long],
            first,
            typed,
            q.columns,
        ) == Type::Long,
{
    lemma_names();
    let types = seq![Type::Long, Type::Long];
    assert(types.drop_last() =~= seq![Type::Long]);
    reveal_with_fuel(super::calls::any_type, 3);
    assert(super::calls::any_type(types) == Type::Long);
}

/// What the name `coalesce` is not.
proof fn lemma_name_of_coalesce()
    ensures
        !super::calls::is_parse_json("coalesce"@),
        "coalesce"@ != "tostring"@,
{
    reveal_strlit("coalesce");
    reveal_strlit("tostring");
    lemma_names();
    assert("coalesce"@[0] != "tostring"@[0]);
}

/// The function `coalesce` of two `long`s is the first value that is there.
#[verifier::spinoff_prover]
proof fn lemma_coalesce_builtin(
    q: Asked,
    values: Seq<Comes>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        values.len() == 2,
        consts.len() == 2,
    ensures
        builtin(q, "coalesce"@, values, seq![Type::Long, Type::Long], consts, written, typed)
            == super::values::of_all(values, |v: Seq<Value>| super::calls::first_present(v)),
{
    let types = seq![Type::Long, Type::Long];
    lemma_names();
    lemma_coalesce_type_of(q, consts[0], typed);
    let taken = Seq::new(2, |i: int| super::calls::taken(q, values[i], types[i], Type::Long));
    assert(taken =~= values);
}

/// The same of a call in the query.
#[verifier::spinoff_prover]
proof fn lemma_coalesce_of_longs(q: Asked, e: Expr, x: Expr, y: Expr, a: Value, b: Value)
    requires
        calls_of(e, "coalesce"@, seq![x, y]),
        value(q, x) == just(a),
        type_of(q, x) == Type::Long,
        value(q, y) == just(Value::Int(1)),
        type_of(q, y) == Type::Long,
        b == Value::Int(1),
    ensures
        value(q, e) == super::values::of_all(
            seq![just(a), just(b)],
            |v: Seq<Value>| super::calls::first_present(v),
        ),
{
    lemma_name_of_coalesce();
    let values = seq![just(a), just(b)];
    let types = seq![Type::Long, Type::Long];
    let of = seq![x, y];
    assert(of[0] == x && of[1] == y);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] value(q, of[i]) == values[i] by {}
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] type_of(q, of[i]) == types[i] by {}
    lemma_not_special("coalesce"@);
    lemma_builtin(q, e, "coalesce"@, of, values, types);
    lemma_coalesce_builtin(
        q,
        values,
        Seq::new(2, |i: int| constant(q, of[i])),
        Seq::new(2, |i: int| super::written_here(q, of[i])),
        typed_by(args_of(e)),
    );
}

/// The first of `n` and 1 that is no null.
proof fn lemma_first_of_two(n: Value)
    requires
        n == Value::Missing || n == Value::Int(-7),
    ensures
        super::calls::first_present(seq![n, Value::Int(1)]) == if n is Missing {
            Value::Int(1)
        } else {
            n
        },
{
    reveal_with_fuel(super::calls::first_present, 3);
    assert(seq![n, Value::Int(1)].drop_first() =~= seq![Value::Int(1)]);
}

/// What `coalesce(n,1)` comes to.
#[verifier::spinoff_prover]
proof fn lemma_coalesce_value(q: Asked, e: Expr, x: Expr, y: Expr, n: Value, got: Value)
    requires
        calls_of(e, "coalesce"@, seq![x, y]),
        value(q, x) == just(n),
        type_of(q, x) == Type::Long,
        value(q, y) == just(Value::Int(1)),
        type_of(q, y) == Type::Long,
        super::calls::first_present(seq![n, Value::Int(1)]) == got,
    ensures
        value(q, e) == just(got),
{
    hide(value);
    hide(type_of);
    hide(super::calls::first_present);
    lemma_coalesce_of_longs(q, e, x, y, n, Value::Int(1));
    lemma_of_all_two(n, Value::Int(1), |v: Seq<Value>| super::calls::first_present(v));
}

/// `D | project i, x=coalesce(n,1)`: 1 where `n` is null, else `n`.
#[verifier::spinoff_prover]
proof fn lemma_coalesce(q: Asked, e: Expr, x: Expr, y: Expr, n: Value)
    requires
        calls_of(e, "coalesce"@, seq![x, y]),
        value(q, x) == just(n),
        type_of(q, x) == Type::Long,
        value(q, y) == just(Value::Int(1)),
        type_of(q, y) == Type::Long,
        n == Value::Missing || n == Value::Int(-7),
    ensures
        n is Missing ==> value(q, e)(Ok(Value::Int(1))) && !value(q, e)(Ok(Value::Missing)),
        !(n is Missing) ==> value(q, e)(Ok(Value::Int(-7))) && !value(q, e)(Ok(Value::Int(1))),
{
    hide(value);
    hide(type_of);
    let got = if n is Missing {
        Value::Int(1)
    } else {
        n
    };
    lemma_first_of_two(n);
    lemma_coalesce_value(q, e, x, y, n, got);
    assert(just(got)(Ok::<Value, Stop>(got)));
}

/// A function of two values that have one outcome each.
proof fn lemma_of_all_two(a: Value, b: Value, make: spec_fn(Seq<Value>) -> Value)
    ensures
        super::values::of_all(seq![just(a), just(b)], make) == just(make(seq![a, b])),
{
    let may = seq![just(a), just(b)];
    let fates = seq![Ok::<Value, Stop>(a), Ok::<Value, Stop>(b)];
    assert(crate::told::outcomes::drawn(may, fates));
    assert forall|others: Seq<Fate<Value>>| #[trigger]
        crate::told::outcomes::drawn(may, others) implies others =~= fates by {
        assert(may[0](others[0]));
        assert(may[1](others[1]));
    }
    reveal_with_fuel(each, 3);
    assert(crate::told::outcomes::in_order(fates) matches Ok(said) && said =~= seq![a, b]);
    assert(super::values::of_all(may, make) =~= just(make(seq![a, b])));
}

// ------------------------------------------------------------------ Kusto's answers
/// `n == 5.5` of a `long` 5 is true: the `real` at the right is cut.
proof fn lemma_real_beside_long_is_cut(q: Asked, bits: u64)
    requires
        cast(Value::Real(bits), Kind::Int, None, Fraction::Cut) == Value::Int(5),
        by_row(q, "conversion"@, "real::long"@, seq![just(Value::Real(bits))]) == just(
            Value::Int(5),
        ),
        !told_truth(by_box(q, "=="@, seq![just(Value::Int(5)), just(Value::Real(bits))]))(
            Ok(Truth::False),
        ),
    ensures
        ({
            let may = compared_to(
                q,
                "=="@,
                just(Value::Int(5)),
                Type::Long,
                just(Value::Real(bits)),
                Type::Real,
                Some(Value::Real(bits)),
            );
            may(Ok(Truth::True)) && !may(Ok(Truth::False))
        }),
{
    lemma_operators();
    reveal_strlit("real");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("real::long");
    assert(super::values::type_name(Type::Real) + "::"@ + super::values::type_name(Type::Long)
        =~= "real::long"@);
    let (five, half) = (Value::Int(5), Value::Real(bits));
    assert(converted(q, just(half), Type::Real, Type::Long) == just(five));
    lemma_compared(q, "=="@, five, Type::Long, five, Type::Long);
    lemma_equal_ints(q, 5, 5);
    let core = both_of(
        just(five),
        just(five),
        |x: Value, y: Value| related(q, "=="@, one(x), one(y)),
    );
    lemma_both(five, five, |x: Value, y: Value| related(q, "=="@, one(x), one(y)));
    assert(core == only(Truth::True));
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `n in~ (5)` of a `long` is `in`, not a comparison of texts.
proof fn lemma_in_any_case_of_a_number(q: Asked)
    ensures
        ({
            let m = Member { value: Value::Int(5), ty: Type::Long, written: true, tabled: false };
            let may = folded_member(q, just(Value::Int(5)), Type::Long, None, m);
            may(Ok(Truth::True)) && !may(Ok(Truth::False))
        }),
{
    lemma_compared(q, "=="@, Value::Int(5), Type::Long, Value::Int(5), Type::Long);
    lemma_equal_ints(q, 5, 5);
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// A column `""` is not in `dynamic([null])`; of a `""` that the query writes
/// either is allowed.
proof fn lemma_null_of_a_dynamic_is_no_text(q: Asked)
    ensures
        ({
            let m = Member { value: Value::Missing, ty: Type::Dyn, written: true, tabled: false };
            let empty = Value::Str(Seq::empty());
            let column = equals_member(q, just(empty), Type::Str, None, m);
            let written = equals_member(q, just(empty), Type::Str, Some(empty), m);
            &&& column(Ok(Truth::False))
            &&& !column(Ok(Truth::True))
            &&& written(Ok(Truth::True))
            &&& written(Ok(Truth::False))
        }),
{
}

/// `s in (dynamic([true]))` is true of "True" and not of "true".
proof fn lemma_bool_member_is_capitalised(q: Asked)
    ensures
        ({
            let m = Member {
                value: Value::Bool(true),
                ty: Type::Dyn,
                written: true,
                tabled: false,
            };
            let may = equals_member(q, just(Value::Str("true"@)), Type::Str, None, m);
            may(Ok(Truth::False)) && !may(Ok(Truth::True))
        }),
{
    reveal_strlit("true");
    reveal_strlit("True");
    assert("true"@[0] != "True"@[0]);
    lemma_compared(q, "=="@, Value::Str("true"@), Type::Str, Value::Str("True"@), Type::Str);
    lemma_equal_texts(q, "true"@, "True"@);
    assert(only(Truth::False)(Ok(Truth::False)));
}

/// `s == g` compares the `guid`'s small letters as they are.
proof fn lemma_string_beside_guid(q: Asked, upper: Text, guid: Text)
    requires
        upper != guid,
        by_row(q, "conversion"@, "guid::string"@, seq![just(Value::Str(guid))]) == just(
            Value::Str(guid),
        ),
        !told_truth(by_box(q, "=="@, seq![just(Value::Str(upper)), just(Value::Str(guid))]))(
            Ok(Truth::True),
        ),
    ensures
        ({
            let may = compared(
                q,
                "=="@,
                just(Value::Str(upper)),
                Type::Str,
                just(Value::Str(guid)),
                Type::Guid,
            );
            may(Ok(Truth::False)) && !may(Ok(Truth::True))
        }),
{
    lemma_operators();
    reveal_strlit("guid");
    reveal_strlit("string");
    reveal_strlit("::");
    reveal_strlit("guid::string");
    assert(super::values::type_name(Type::Guid) + "::"@ + super::values::type_name(Type::Str)
        =~= "guid::string"@);
    let held = just(Value::Str(guid));
    assert(converted(q, held, Type::Guid, Type::Str) =~= held);
    let (a, b) = (Value::Str(upper), Value::Str(guid));
    lemma_both(a, b, |x: Value, y: Value| related(q, "=="@, one(x), one(y)));
    lemma_equal_texts(q, upper, guid);
    assert(only(Truth::False)(Ok(Truth::False)));
}

/// A column of no known type may be compared as what it holds, a `dynamic` is
/// converted.
proof fn lemma_column_of_no_known_type(q: Asked)
    requires
        by_row(q, "conversion"@, "dynamic::long"@, seq![just(Value::Int(7))]) == just(
            Value::Int(5),
        ),
    ensures
        ({
            let (seven, five) = (just(Value::Int(7)), just(Value::Int(5)));
            let unknown = compared(q, "=="@, seven, Type::Unknown, five, Type::Long);
            let dynamic = compared(q, "=="@, seven, Type::Dyn, five, Type::Long);
            &&& unknown(Ok(Truth::True))
            &&& unknown(Ok(Truth::False))
            &&& dynamic(Ok(Truth::True))
            &&& !dynamic(Ok(Truth::False))
        }),
{
    lemma_operators();
    reveal_strlit("dynamic");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("dynamic::long");
    assert(super::values::type_name(Type::Dyn) + "::"@ + super::values::type_name(Type::Long)
        =~= "dynamic::long"@);
    let (seven, five) = (Value::Int(7), Value::Int(5));
    lemma_both(five, five, |x: Value, y: Value| related(q, "=="@, one(x), one(y)));
    lemma_both(seven, five, |x: Value, y: Value| related(q, "=="@, one(x), one(y)));
    lemma_equal_ints(q, 5, 5);
    lemma_equal_ints(q, 7, 5);
    assert(only(Truth::True)(Ok(Truth::True)));
    assert(only(Truth::False)(Ok(Truth::False)));
}

/// `datetime + dynamic(3600)` is 3600 ticks on, and of "01:00:00" null.
proof fn lemma_dynamic_beside_a_time(at: int)
    ensures
        result_type(Sign::Plus, Type::Time, Type::Dyn) == Type::Time,
        result_type(Sign::Minus, Type::Time, Type::Dyn) == Type::Span,
        timed_value(Sign::Plus, Type::Time, Value::Int(3600), Value::Time(at), false)
            == Value::Time(at + 360000),
        timed_value(Sign::Plus, Type::Time, Value::Str("01:00:00"@), Value::Time(at), false)
            == Value::Missing,
{
}

/// The typed side of a choice wins over a `dynamic`, and `coalesce` passes over
/// "" of any type, giving the last where all are empty.
proof fn lemma_choices()
    ensures
        either_type(Type::Dyn, Type::Long) == Type::Long,
        either_type(Type::Str, Type::Dyn) == Type::Str,
        first_present(seq![Value::Str(Seq::empty()), Value::Str("q"@)]) == Value::Str("q"@),
        first_present(seq![Value::Missing, Value::Str(Seq::empty())]) == Value::Str(Seq::empty()),
{
    reveal_strlit("q");
    reveal_with_fuel(first_present, 3);
    let empty = Value::Str(Seq::empty());
    assert(Value::Str("q"@) != empty) by {
        assert("q"@.len() == 1);
    }
    assert(seq![empty, Value::Str("q"@)].drop_first() =~= seq![Value::Str("q"@)]);
    assert(seq![Value::Missing, empty].drop_first() =~= seq![empty]);
}

/// A date in JSON is read as a `datetime`, and may stay its text.
proof fn lemma_a_date_in_json(at: int)
    requires
        text_read(Type::Time, seq!['2', '0', '2', '4', '-', '0', '1', '-', '0', '2']) == Some(
            Value::Time(at),
        ),
    ensures
        ({
            let text = Value::Str(seq!['2', '0', '2', '4', '-', '0', '1', '-', '0', '2']);
            let may = either_revived(just(text));
            &&& may(Ok(Value::Time(at)))
            &&& may(Ok(text))
            &&& !may(Ok(Value::Missing))
        }),
{
    let s = seq!['2', '0', '2', '4', '-', '0', '1', '-', '0', '2'];
    let text = Value::Str(s);
    assert(digits_at(s, 0, 4));
    assert(digits_at(s, 5, 2));
    assert(digits_at(s, 8, 2));
    assert(dated(s));
    assert(!guid_like(s));
    assert(revived(text) == Value::Time(at));
    lemma_mapped(text, |v: Value| revived(v));
    assert(either_revived(just(text))(Ok::<Value, Stop>(Value::Time(at))));
    assert(either_revived(just(text))(Ok::<Value, Stop>(text)));
}

/// `replace_regex`'s `\1` is a group, `\\` a `\`, and `\n` stays two
/// characters.
proof fn lemma_rewrites()
    ensures
        dollars(seq!['\\', '1']) == seq!['$', '1'],
        dollars(seq!['\\', '\\']) == seq!['\\'],
        dollars(seq!['\\', 'n']) == seq!['\\', 'n'],
{
    reveal_with_fuel(dollars, 3);
    assert(seq!['\\', '1'].skip(2) =~= Seq::<char>::empty());
    assert(seq!['\\', '\\'].skip(2) =~= Seq::<char>::empty());
    assert(seq!['\\', 'n'].skip(1) =~= seq!['n']);
    assert(seq!['n'].skip(1) =~= Seq::<char>::empty());
    assert(dollars(seq!['\\', '1']) =~= seq!['$', '1']);
    assert(dollars(seq!['\\', '\\']) =~= seq!['\\']);
    assert(dollars(seq!['\\', 'n']) =~= seq!['\\', 'n']);
}

/// A `null` in JSON is at its path, a name that is not there is not.
proof fn lemma_null_at_a_path(name: Text, other: Text)
    requires
        name != other,
    ensures
        json_at(Json::Object(seq![(name, Json::Null)]), seq![Value::Str(name)]) == Some(Json::Null),
        json_at(Json::Object(seq![(name, Json::Null)]), seq![Value::Str(other)]) is None,
{
    let items = seq![(name, Json::Null)];
    reveal_with_fuel(json_at, 2);
    reveal_with_fuel(member_of, 2);
    assert(seq![Value::Str(name)].drop_first() =~= Seq::<Value>::empty());
    assert(items.drop_last() =~= Seq::<(Text, Json)>::empty());
}

/// `range(5, 1)` is null, `range(5, 5)` is `[5]`; a key "" is left out of a bag.
proof fn lemma_empty_range_and_key()
    ensures
        steps_of(5, 1, 1, |n: int| Value::Int(n)) == Value::Missing,
        steps_of(5, 5, 1, |n: int| Value::Int(n)) == Value::List(seq![Value::Int(5)]),
        bag(seq![Value::Str(Seq::empty()), Value::Int(1)]) == Seq::<(Text, Value)>::empty(),
{
    let make = |n: int| Value::Int(n);
    assert(steps_of(5, 5, 1, make)->List_0 =~= seq![Value::Int(5)]);
    reveal_with_fuel(bag, 2);
    let values = seq![Value::Str(Seq::empty()), Value::Int(1)];
    assert(values.take(0) =~= Seq::<Value>::empty());
}

/// `true + n` of a `long` 5 is 6.
proof fn lemma_bool_adds_as_a_number(q: Asked)
    requires
        by_row(q, "conversion"@, "bool::long"@, seq![just(Value::Bool(true))]) == just(
            Value::Int(1),
        ),
        by_row(q, "arithmetic"@, "add"@, seq![just(Value::Int(1)), just(Value::Int(5))]) == just(
            Value::Int(6),
        ),
        !by_box(q, "+"@, seq![just(Value::Bool(true)), just(Value::Int(5))])(Ok(Value::Int(7))),
    ensures
        ({
            let may = sum(
                q,
                Sign::Plus,
                just(Value::Bool(true)),
                Type::Bool,
                just(Value::Int(5)),
                Type::Long,
                None,
            );
            may(Ok(Value::Int(6))) && !may(Ok(Value::Int(7)))
        }),
{
    reveal_strlit("bool");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("bool::long");
    assert(super::values::type_name(Type::Bool) + "::"@ + super::values::type_name(Type::Long)
        =~= "bool::long"@);
    assert(converted(q, just(Value::Bool(true)), Type::Bool, Type::Long) == just(Value::Int(1)));
    assert(just(Value::Int(6))(Ok::<Value, Stop>(Value::Int(6))));
}

/// `datetime_diff` counts weeks as a `real`, `tostring(todecimal(1))` may be
/// "1", and `bin` of a `long` by a `real` is a `real`.
proof fn lemma_result_shapes()
    ensures
        of_weeks(Some(Value::Str("week"@))),
        !of_weeks(Some(Value::Str("day"@))),
        without_point_zero(Value::Str(seq!['1', '.', '0'])) == Value::Str(seq!['1']),
        binned_type(seq![Type::Long, Type::Real]) == Type::Real,
        binned_type(seq![Type::Int, Type::Long]) == Type::Long,
        binned_back(Value::Int(17), Value::Int(-5)) == Value::Int(20),
        binned_back(Value::Int(-17), Value::Int(-5)) == Value::Int(-15),
{
    reveal_strlit("week");
    reveal_strlit("day");
    assert(fold(Case::Ascii, "week"@) =~= "week"@);
    assert(fold(Case::Ascii, "day"@).len() == 3);
    assert(seq!['1', '.', '0'].take(1) =~= seq!['1']);
    assert(((-17int) / 5) * -5 == 20) by (nonlinear_arith);
    assert((17int / 5) * -5 == -15) by (nonlinear_arith);
}

/// The bins of a time are the same whichever start of one they are counted from
/// (`calls::binned_from`).
proof fn lemma_same_bins(t: int, at: int, k: int)
    requires
        k > 0,
        starts_a_bin(at, Value::Duration(k)),
    ensures
        bin(Value::Time(t), Value::Duration(k), Value::Time(at)) == bin(
            Value::Time(t),
            Value::Duration(k),
            Value::Time(year_one()),
        ),
{
    let first = year_one();
    let n = (at - first) / k;
    let (steps, rest) = ((t - first) / k, (t - first) % k);
    lemma_fundamental_div_mod(at - first, k);
    lemma_fundamental_div_mod(t - first, k);
    assert(at - first == k * n) by {
        if at == first {
            lemma_fundamental_div_mod_converse(0, k, 0, 0);
        }
    }
    assert(t - at == (steps - n) * k + rest) by (nonlinear_arith)
        requires
            at - first == k * n,
            t - first == k * steps + rest,
    ;
    lemma_fundamental_div_mod_converse(t - at, k, steps - n, rest);
    assert(at + (steps - n) * k == first + steps * k) by (nonlinear_arith)
        requires
            at - first == k * n,
    ;
}

/// `ago` of a null that the query writes is the time of the run, and of one that a row has
/// null; `bin(t, 7d)` is the Monday, whose first is that of the year 1.
proof fn lemma_run_moved(now: int, hour: int)
    requires
        hour == 3600 * second(),
        fits(now - hour),
    ensures
        ({
            let ago = |d: Value, c: Option<Value>| run_moved(now, Operation::Subtract, just(d), c);
            &&& ago(Value::Missing, Some(Value::Missing)) == just(Value::Time(now))
            &&& ago(Value::Missing, None)(Ok(Value::Missing))
            &&& ago(Value::Duration(hour), Some(Value::Duration(hour)))(Ok(Value::Time(now - hour)))
        }),
        // Monday 29 December 1969.
        starts_a_bin(-3 * 86400 * second(), Value::Duration(7 * 86400 * second())),
{
    let null = just(Value::Missing);
    assert(null(Ok::<Value, Stop>(Value::Missing)));
    let one_hour = just(Value::Duration(hour));
    assert(one_hour(Ok::<Value, Stop>(Value::Duration(hour))));
    assert((-3 * 86400 * second() - year_one()) % (7 * 86400 * second()) == 0) by (compute);
}

/// `* has "4625.0"` may find a `real` column that holds it, and no `long` one.
proof fn lemma_number_with_a_point(q: Asked, name: Text, text: Text, n: Value, x: Value)
    requires
        number_searched(text) is None,
        read_number(text) == Some(n),
        read(q, name, Type::Real) == just(x),
        read(q, name, Type::Long) == just(x),
        !(x is Missing),
        x matches Value::Real(r) ==> is_finite(r),
        key(x) == key(n),
    ensures
        ({
            let needle = Some(Value::Str(text));
            let right = just(Value::Str(text));
            let of_real = star_column(
                q,
                Looked::Word(WordPart::Whole),
                false,
                name,
                Type::Real,
                right,
                Type::Str,
                needle,
            );
            let long = star_column(
                q,
                Looked::Word(WordPart::Whole),
                false,
                name,
                Type::Long,
                right,
                Type::Str,
                needle,
            );
            of_real(Ok(Truth::True)) && !long(Ok(Truth::True))
        }),
{
    assert(just(x)(Ok::<Value, Stop>(x)));
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `n == "5"` of a `long` 5 is true: the text is read as a `long`.
proof fn lemma_text_beside_long(q: Asked, text: Text)
    requires
        read_number(text) == Some(Value::Int(5)),
        by_row(q, "conversion"@, "string::long"@, seq![just(Value::Str(text))]) == just(
            Value::Int(5),
        ),
        !told_truth(by_box(q, "=="@, seq![just(Value::Int(5)), just(Value::Str(text))]))(
            Ok(Truth::False),
        ),
    ensures
        ({
            let may = compared_to(
                q,
                "=="@,
                just(Value::Int(5)),
                Type::Long,
                just(Value::Str(text)),
                Type::Str,
                Some(Value::Str(text)),
            );
            may(Ok(Truth::True)) && !may(Ok(Truth::False))
        }),
{
    lemma_operators();
    reveal_strlit("string");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("string::long");
    assert(super::values::type_name(Type::Str) + "::"@ + super::values::type_name(Type::Long)
        =~= "string::long"@);
    let five = Value::Int(5);
    assert(converted(q, just(Value::Str(text)), Type::Str, Type::Long) == just(five));
    lemma_both(five, five, |x: Value, y: Value| related(q, "=="@, one(x), one(y)));
    lemma_equal_ints(q, 5, 5);
    assert(only(Truth::True)(Ok(Truth::True)));
}

/// `parse_json` of a `dynamic` column's string keeps it.
proof fn lemma_parse_json_of_a_column(q: Asked, text: Text)
    ensures
        ({
            let may = parsed(q, just(Value::Str(text)), Type::Dyn, false);
            may(Ok(Value::Str(text))) && !may(Ok(Value::List(Seq::empty())))
        }),
{
    assert(just(Value::Str(text))(Ok::<Value, Stop>(Value::Str(text))));
}

/// `d[true]` is `d[1]`.
proof fn lemma_index_by_a_bool()
    ensures
        ({
            let d = Value::List(seq![Value::Int(7), Value::Int(8)]);
            let may = indexed(just(d), Type::Dyn, true, just(Value::Bool(true)));
            may(Ok(Value::Int(8))) && !may(Ok(Value::Int(7)))
        }),
{
    let d = Value::List(seq![Value::Int(7), Value::Int(8)]);
    let next = |k: Value|
        match one(k) {
            Value::Str(name) => super::values::member(just(d), Type::Dyn, true, name),
            Value::Int(n) => super::values::mapped(
                readings(just(d), Type::Dyn, true, true),
                |u: Value| element(u, n),
            ),
            Value::Bool(b) => super::values::mapped(
                readings(just(d), Type::Dyn, true, true),
                |u: Value|
                    element(
                        u,
                        if b {
                            1
                        } else {
                            0
                        },
                    ),
            ),
            _ => just(Value::Missing),
        };
    assert(one(Value::Bool(true)) == Value::Bool(true));
    lemma_bind(Value::Bool(true), next);
    lemma_bind(d, |v: Value| super::values::bind(just(Value::Bool(true)), next));
    lemma_mapped(d, |u: Value| element(u, 1));
    assert(indexed(just(d), Type::Dyn, true, just(Value::Bool(true))) =~= just(Value::Int(8)));
}

/// `x between (datetime(…) .. 1d)` of a column of no known type ends a day
/// after it starts.
proof fn lemma_between_a_span(q: Asked, e: Expr, x: Expr, low: Expr, high: Expr)
    requires
        e.says matches Says::Between(op, of, lo, hi) && *of == x && *lo == low && *hi == high && op@
            == "between"@,
        type_of(q, x) == Type::Unknown,
        super::constant(q, x) is None,
        type_of(q, low) == Type::Time,
        type_of(q, high) == Type::Span,
    ensures
        ({
            let (a, lo) = (value(q, x), value(q, low));
            let hi = sum(q, Sign::Plus, lo, Type::Time, value(q, high), Type::Span, None);
            test(q, e) == all_of(
                seq![
                    compared(q, ">="@, a, Type::Unknown, lo, Type::Time),
                    compared(q, "<="@, a, Type::Unknown, hi, Type::Time),
                ],
            )
        }),
{
    let (a, lo) = (value(q, x), value(q, low));
    let hi = sum(q, Sign::Plus, lo, Type::Time, value(q, high), Type::Span, None);
    assert(super::values::compared_sides(
        q,
        ">="@,
        a,
        Type::Unknown,
        None,
        lo,
        Type::Time,
        super::constant(q, low),
    ) == compared(q, ">="@, a, Type::Unknown, lo, Type::Time)) by {
        lemma_orders();
    }
    assert(super::values::compared_sides(q, "<="@, a, Type::Unknown, None, hi, Type::Time, None)
        == compared(q, "<="@, a, Type::Unknown, hi, Type::Time)) by {
        lemma_orders();
    }
    assert(test(q, e) == shaped(q, e));
}

/// `>=` and `<=` ask no equality.
proof fn lemma_orders()
    ensures
        !super::values::equality(">="@),
        !super::values::equality("<="@),
{
    reveal_strlit(">=");
    reveal_strlit("<=");
    reveal_strlit("==");
    reveal_strlit("!=");
    reveal_strlit("<>");
    assert(">="@[0] == '>' && "<="@[0] == '<' && "<="@[1] == '=' && "<>"@[1] == '>');
}

/// A `dynamic` literal in `in`'s list keeps its texts.
proof fn lemma_listed_dynamic(q: Asked, e: Expr, x: Expr, d: Expr, c: Constant, v: Value)
    requires
        e.says matches Says::Among(_, a, Set::Listed(of)) && *a == x && of@.len() == 1 && of@[0]
            == d,
        d.says == Says::Dynamic(c),
        written(c) == Some(v),
    ensures
        super::member_values(q, e) == seq![just(v)],
{
    reveal_with_fuel(super::member_values, 1);
    assert(super::member_values(q, e) =~= seq![just(v)]);
}

/// `g in ("")` is false of a null `guid`: the text is no `guid`, so it is
/// dropped from the list.
proof fn lemma_no_guid_is_dropped(q: Asked)
    requires
        by_row(q, "conversion"@, "string::guid"@, seq![just(Value::Str(Seq::empty()))]) == just(
            Value::Missing,
        ),
    ensures
        ({
            let m = Member {
                value: Value::Str(Seq::empty()),
                ty: Type::Str,
                written: true,
                tabled: false,
            };
            let may = equals_member(q, just(Value::Missing), Type::Guid, None, m);
            may(Ok(Truth::False)) && !may(Ok(Truth::Unknown))
        }),
{
    reveal_strlit("string");
    reveal_strlit("::");
    reveal_strlit("guid");
    reveal_strlit("string::guid");
    assert(super::values::type_name(Type::Str) + "::"@ + super::values::type_name(Type::Guid)
        =~= "string::guid"@);
    assert(converted(q, just(Value::Str(Seq::empty())), Type::Str, Type::Guid) == just(
        Value::Missing,
    ));
    assert(just(Value::Missing)(Ok(Value::Missing)));
}

/// A column `""` is not in `(guid(null))`, while `"" == guid(null)` is true.
proof fn lemma_null_guid_beside_a_string(q: Asked)
    requires
        by_row(q, "conversion"@, "guid::string"@, seq![just(Value::Missing)]) == just(
            Value::Str(Seq::empty()),
        ),
        !told_truth(by_box(q, "=="@, seq![just(Value::Str(Seq::empty())), just(Value::Missing)]))(
            Ok(Truth::False),
        ),
    ensures
        ({
            let empty = Value::Str(Seq::empty());
            let m = Member { value: Value::Missing, ty: Type::Guid, written: true, tabled: false };
            &&& !equals_member(q, just(empty), Type::Str, None, m)(Ok(Truth::True))
            &&& !compared(q, "=="@, just(empty), Type::Str, just(Value::Missing), Type::Guid)(
                Ok(Truth::False),
            )
        }),
{
    reveal_strlit("guid");
    reveal_strlit("string");
    reveal_strlit("::");
    reveal_strlit("guid::string");
    assert(super::values::type_name(Type::Guid) + "::"@ + super::values::type_name(Type::Str)
        =~= "guid::string"@);
    let empty = Value::Str(Seq::empty());
    assert(converted(q, just(Value::Missing), Type::Guid, Type::Str) =~= just(empty));
    lemma_compared(q, "=="@, empty, Type::Str, empty, Type::Str);
}

/// A null is not in a table's null of a typed column.
proof fn lemma_null_in_a_table(q: Asked)
    ensures
        ({
            let null = seq![Ok::<Value, Stop>(Value::Missing)];
            let typed = spread_all(null, seq![(Type::Long, false)], true);
            &&& typed matches Ok(t) && t.len() == 1 && tabled_null(t[0])
            &&& !equals_member(q, just(Value::Missing), Type::Long, None, typed->Ok_0[0])(
                Ok(Truth::Unknown),
            )
        }),
{
    reveal_with_fuel(spread_all, 2);
    let null = seq![Ok::<Value, Stop>(Value::Missing)];
    assert(null.drop_last() =~= Seq::<Fate<Value>>::empty());
}

// ------------------------------------------------------------------ Kusto's later answers
/// A null constant is null as a `bool`, a `bool` of a `dynamic` is "true" and
/// one of a `bool` "True", a whole number has its digits, and a text too short
/// for a `guid` is null as one.
proof fn lemma_constants_read(q: Asked)
    ensures
        read_constant(Type::Long, Type::Bool, Value::Missing) == Some(Value::Missing),
        read_constant(Type::Dyn, Type::Str, Value::Bool(true)) == Some(Value::Str("true"@)),
        read_constant(Type::Bool, Type::Str, Value::Bool(true)) == Some(Value::Str("True"@)),
        read_constant(Type::Long, Type::Str, Value::Int(5)) == Some(Value::Str(whole_text(5))),
        read_constant(Type::Dyn, Type::Guid, Value::Str(seq!['a'])) == Some(Value::Missing),
{
}

/// Beside an `int` a `dynamic`, a `real` and a text are read as a `long`.
proof fn lemma_beside_an_int(q: Asked, a: Comes, b: Comes)
    ensures
        brought(q, true, a, Type::Dyn, b, Type::Int) == Some(
            (converted(q, a, Type::Dyn, Type::Long), b),
        ),
        brought(q, true, a, Type::Int, b, Type::Real) == Some(
            (a, converted(q, b, Type::Real, Type::Long)),
        ),
        brought(q, true, a, Type::Int, b, Type::Str) == Some(
            (a, converted(q, b, Type::Str, Type::Long)),
        ),
{
}

/// Beside a time a whole number counts its ticks from either side, and a
/// `real` at the right of one with its fraction cut.
proof fn lemma_ticks_beside_times(q: Asked, a: Comes, b: Comes)
    ensures
        brought(q, true, a, Type::Long, b, Type::Span) == Some(
            (converted(q, a, Type::Long, Type::Span), b),
        ),
        brought(q, true, a, Type::Span, b, Type::Real) matches Some((x, y)) && x == a,
        real_ticks(Value::Missing, Type::Span) == Value::Missing,
{
}

/// `==` of two `dynamic`s is refused, so anything is said of it.
proof fn lemma_two_dynamics_refused(q: Asked, e: Expr, x: Expr, y: Expr, t: Fate<Truth>)
    requires
        compares(e, "=="@, x, y),
        !(x.says is Star) && !(y.says is Star),
        type_of(q, x) == Type::Dyn,
        type_of(q, y) == Type::Dyn,
    ensures
        test(q, e)(t),
{
    lemma_operators();
    reveal_with_fuel(test, 2);
    reveal_with_fuel(shaped, 2);
}

/// Of a needle that is not written, simple folding may be taken as well as
/// ASCII folding.
proof fn lemma_any_folding(q: Asked, s: Text, v: Text)
    ensures
        of_needle(q, Looked::Contains, false, false, just(Value::Str(s)), just(Value::Str(v)))(
            Ok(said(held(q, Looked::Contains, Case::Simple, s, v))),
        ),
{
    lemma_both(
        Value::Str(s),
        Value::Str(v),
        |x: Value, y: Value| any_folding(q, Looked::Contains, text_of(x), text_of(y)),
    );
}

/// `startswith` reads of a `dynamic` what `tostring` gives.
proof fn lemma_start_of_a_dynamic(q: Asked, x: Comes, needle: Option<Value>)
    ensures
        read_loose(q, x, Looked::Starts, needle) == converted(q, x, Type::Dyn, Type::Str),
{
}

/// `substring` from a null start is "".
proof fn lemma_substring_of_null(s: Text)
    ensures
        substring(just(Value::Str(s)), seq![just(Value::Str(s)), just(Value::Missing)])(
            Ok(Value::Str(Seq::empty())),
        ),
{
    let cut = substring(just(Value::Str(s)), seq![just(Value::Str(s)), just(Value::Missing)]);
    assert(just(Value::Str(s))(Ok::<Value, Stop>(Value::Str(s))));
    assert(just(Value::Missing)(Ok::<Value, Stop>(Value::Missing)));
    assert(cut(Ok(Value::Str(Seq::empty()))));
}

/// `-x` of an `int` that the query does not settle is a `long`.
proof fn lemma_minus_an_int(q: Asked, e: Expr, x: Expr)
    requires
        e.says matches Says::Minus(a) && *a == x,
        type_of(q, x) == Type::Int,
        constant(q, x) is None,
    ensures
        type_of(q, e) == Type::Long,
{
    reveal_with_fuel(type_of, 2);
}

/// The box of a function that gives a text may be "" where it is null.
proof fn lemma_null_box_of_a_text(q: Asked, name: Text, args: Seq<Comes>)
    requires
        by_box(q, name, args)(Ok(Value::Missing)),
    ensures
        text_box(q, name, args)(Ok(Value::Str(Seq::empty()))),
{
    assert(by_box(q, name, args)(Ok::<Value, Stop>(Value::Missing)));
}

/// Open: a null `dynamic` may `has_cs` the empty text of a column, or have no
/// word. No answer of Kusto to it is recorded, so both are allowed.
proof fn lemma_null_has_the_empty_text(q: Asked)
    ensures
        ({
            let empty = just(Value::Str(Seq::empty()));
            let may = text_test(
                q,
                Looked::Word(WordPart::Whole),
                true,
                just(Value::Missing),
                Type::Dyn,
                empty,
                Type::Str,
                None,
            );
            may(Ok(Truth::True)) && may(Ok(Truth::False))
        }),
{
    assert(just(Value::Missing)(Ok::<Value, Stop>(Value::Missing)));
    assert(just(Value::Str(Seq::empty()))(Ok::<Value, Stop>(Value::Str(Seq::empty()))));
    assert(one(Value::Missing) is Missing);
}

/// `d in ("a", 1)` is one Kusto answers, as `d in (1, "a")` is not.
proof fn lemma_first_member_decides(q: Asked, one_: Expr)
    requires
        writes(one_, Constant::Int(1), Type::Long),
    ensures
        !refused_member(q, Type::Dyn, one_, false),
        refused_member(q, Type::Dyn, one_, true),
{
    reveal_with_fuel(type_of, 2);
}

/// `l in (dynamic(null))` is one Kusto answers.
proof fn lemma_in_a_dynamic_null(q: Asked, m: Expr, c: Constant)
    requires
        m.says == Says::Dynamic(c),
        written(c) == Some(Value::Missing),
    ensures
        !refused_member(q, Type::Long, m, true),
{
    reveal_with_fuel(type_of, 2);
}

/// A constant past an `int`'s range is not read as one.
proof fn lemma_no_room_in_an_int()
    ensures
        read_constant(Type::Dyn, Type::Int, Value::Int(3000000000)) is None,
        read_constant(Type::Dyn, Type::Long, Value::Int(3000000000)) == Some(
            Value::Int(3000000000),
        ),
{
}

/// A `real` at the left of a `timespan` is compared with its ticks: `1s` has
/// 10000000 of them.
proof fn lemma_real_beside_ticks(q: Asked, a: Comes, b: Comes)
    ensures
        brought(q, true, a, Type::Real, b, Type::Span) matches Some((x, y)) && x == a,
        ticks_of(Value::Duration(1_000_000_000)) == Value::Int(10_000_000),
{
}

/// `substring(s, true)`, which Kusto's analyser refuses (KS134), may give
/// anything.
proof fn lemma_substring_from_true(s: Text, f: Fate<Value>)
    ensures
        substring(just(Value::Str(s)), seq![just(Value::Str(s)), just(Value::Bool(true))])(f),
{
    assert(just(Value::Str(s))(Ok::<Value, Stop>(Value::Str(s))));
    assert(just(Value::Bool(true))(Ok::<Value, Stop>(Value::Bool(true))));
    assert(super::calls::placed(Value::Bool(true)) is None);
}

/// A word that is neither `true` nor `false` is no `bool`.
proof fn lemma_no_bool_in_a_word(s: Text)
    requires
        fold(Case::Ascii, s) != "true"@,
        fold(Case::Ascii, s) != "false"@,
        read_number(s) is None,
        super::texts::letters_only(Some(Value::Str(s))),
    ensures
        written_text(Type::Bool, s) == Some(Value::Missing),
{
}

/// An operator on texts that is not case-sensitive, of a needle that the query
/// writes and that is not ASCII: both texts are made small.
proof fn lemma_on_strings_made_small(q: Asked, op: Text, looked: Looked, s: Text, v: Text)
    requires
        text_operator(op) == Some((looked, false, false)),
        !ascii_text(v),
    ensures
        on_text(
            q,
            op,
            just(Value::Str(s)),
            Type::Str,
            just(Value::Str(v)),
            Type::Str,
            Some(Value::Str(v)),
        ) == made_small(q, looked, s, v),
{
    lemma_both(
        Value::Str(s),
        Value::Str(v),
        |x: Value, y: Value|
            super::texts::cased(
                q,
                looked,
                false,
                super::texts::text_of(x),
                super::texts::text_of(y),
            ),
    );
    assert(super::texts::of_texts(q, looked, false, just(Value::Str(s)), just(Value::Str(v)))
        == made_small(q, looked, s, v));
}

/// The operator `=~`.
proof fn lemma_equal_operators()
    ensures
        text_operator("=~"@) == Some((Looked::Equal, false, false)),
{
    reveal_strlit("=~");
}

/// As measured (#5669, comment 8149406306, item 8): `"Σ" contains "σ"` and
/// `"ẞ" =~ "ß"` are true and nothing else, so a needle that is not ASCII is
/// not folded A to Z only, and `"ς" =~ "σ"` is false and nothing else, so it
/// is not folded by Unicode's simple folding either. Each where Unicode's
/// lowercase mapping is what `UnicodeData.txt` says of these letters.
proof fn lemma_needle_made_small(q: Asked)
    requires
        one_to_one(Mapping::Lower, 'Σ') == 'σ',
        one_to_one(Mapping::Lower, 'σ') == 'σ',
        one_to_one(Mapping::Lower, 'ς') == 'ς',
        one_to_one(Mapping::Lower, 'ẞ') == 'ß',
        one_to_one(Mapping::Lower, 'ß') == 'ß',
    ensures
        ({
            let may = on_text(
                q,
                "contains"@,
                just(Value::Str(seq!['Σ'])),
                Type::Str,
                just(Value::Str(seq!['σ'])),
                Type::Str,
                Some(Value::Str(seq!['σ'])),
            );
            may(Ok(Truth::True)) && !may(Ok(Truth::False))
        }),
        ({
            let may = on_text(
                q,
                "=~"@,
                just(Value::Str(seq!['ẞ'])),
                Type::Str,
                just(Value::Str(seq!['ß'])),
                Type::Str,
                Some(Value::Str(seq!['ß'])),
            );
            may(Ok(Truth::True)) && !may(Ok(Truth::False))
        }),
        ({
            let may = on_text(
                q,
                "=~"@,
                just(Value::Str(seq!['ς'])),
                Type::Str,
                just(Value::Str(seq!['σ'])),
                Type::Str,
                Some(Value::Str(seq!['σ'])),
            );
            may(Ok(Truth::False)) && !may(Ok(Truth::True))
        }),
{
    lemma_part_operators();
    lemma_equal_operators();
    let (sigma, small, final_, sharp, eszett) = (
        seq!['Σ'],
        seq!['σ'],
        seq!['ς'],
        seq!['ẞ'],
        seq!['ß'],
    );
    assert(!ascii_text(small)) by {
        assert(small[0] as u32 >= 128);
    }
    assert(!ascii_text(eszett)) by {
        assert(eszett[0] as u32 >= 128);
    }
    reveal(unicode_lower);
    lemma_on_strings_made_small(q, "contains"@, Looked::Contains, sigma, small);
    lemma_on_strings_made_small(q, "=~"@, Looked::Equal, sharp, eszett);
    lemma_on_strings_made_small(q, "=~"@, Looked::Equal, final_, small);
    assert(unicode_lower(sigma, false) =~= small);
    assert(unicode_lower(small, false) =~= small);
    assert(unicode_lower(final_, false) =~= final_);
    assert(unicode_lower(sharp, false) =~= eszett);
    assert(unicode_lower(eszett, false) =~= eszett);
    assert(invariant_lower(sigma) =~= small);
    assert(invariant_lower(small) =~= small);
    assert(invariant_lower(final_) =~= final_);
    assert(invariant_lower(sharp) =~= eszett);
    assert(invariant_lower(eszett) =~= eszett);
    assert(starts(small.skip(0), small)) by {
        assert(small.skip(0).take(1) =~= small);
    }
    assert(contains(small, small));
    assert(fold(Case::Exact, final_) != fold(Case::Exact, small)) by {
        assert(final_[0] != small[0]);
    }
}

/// Open (F9 of #5669's second reading): "İ" is "i" by Unicode's lowercase
/// mapping and stays "İ" by .NET's invariant one, so `"İσ" contains "iσ"` may
/// be true or false.
#[verifier::spinoff_prover]
proof fn lemma_dotted_capital_i(q: Asked)
    requires
        one_to_one(Mapping::Lower, 'İ') == 'i',
        one_to_one(Mapping::Lower, 'i') == 'i',
        one_to_one(Mapping::Lower, 'σ') == 'σ',
    ensures
        ({
            let may = on_text(
                q,
                "contains"@,
                just(Value::Str(seq!['İ', 'σ'])),
                Type::Str,
                just(Value::Str(seq!['i', 'σ'])),
                Type::Str,
                Some(Value::Str(seq!['i', 'σ'])),
            );
            may(Ok(Truth::True)) && may(Ok(Truth::False)) && !may(Ok(Truth::Unknown))
        }),
{
    lemma_part_operators();
    let (dotted, plain) = (seq!['İ', 'σ'], seq!['i', 'σ']);
    assert(!ascii_text(plain)) by {
        assert(plain[1] as u32 >= 128);
    }
    lemma_on_strings_made_small(q, "contains"@, Looked::Contains, dotted, plain);
    assert(lowered(q, Looked::Contains, dotted, plain)) by {
        reveal(unicode_lower);
        assert(unicode_lower(dotted, false) =~= plain);
        assert(unicode_lower(plain, false) =~= plain);
        assert(starts(plain.skip(0), plain)) by {
            assert(plain.skip(0).take(2) =~= plain);
        }
        assert(contains(plain, plain));
    }
    assert(!lowered_invariant(q, Looked::Contains, dotted, plain)) by {
        assert(invariant_lower(dotted) =~= dotted);
        assert(invariant_lower(plain) =~= plain);
        lemma_dotted_not_in(dotted, plain);
    }
}

/// "İσ" holds no "iσ" as it is written.
#[verifier::spinoff_prover]
proof fn lemma_dotted_not_in(dotted: Text, plain: Text)
    requires
        dotted == seq!['İ', 'σ'],
        plain == seq!['i', 'σ'],
    ensures
        !contains(dotted, plain),
{
    assert forall|at: int| 0 <= at <= dotted.len() implies !starts(
        #[trigger] dotted.skip(at),
        plain,
    ) by {
        if at == 0 {
            assert(dotted.skip(0).take(2)[0] == dotted[0]);
        }
    }
}

/// Known difference (#5624): `int(5) == 4294967301` is true in Kusto, which
/// reads the `long` at the right of an `int` by its low 32 bits, and false
/// where the whole number is compared. Both are allowed, and no null.
proof fn lemma_int_reads_low_bits(q: Asked)
    ensures
        low_bits(4294967301) == 5,
        low_bits(-1) == -1,
        low_bits(0x8000_0000) == -0x8000_0000,
        ({
            let may = compared_to(
                q,
                "=="@,
                just(Value::Int(5)),
                Type::Int,
                just(Value::Int(4294967301)),
                Type::Long,
                Some(Value::Int(4294967301)),
            );
            may(Ok(Truth::True)) && may(Ok(Truth::False)) && !may(Ok(Truth::Unknown))
        }),
{
    lemma_operators();
    let (five, far) = (Value::Int(5), Value::Int(4294967301));
    assert(low_of(far) == five);
    assert(converted(q, just(far), Type::Long, Type::Long) == just(far));
    lemma_equal_ints(q, 5, 4294967301);
    lemma_equal_ints(q, 5, 5);
    let holds = |x: Value, y: Value| related(q, "=="@, one(x), one(y));
    lemma_both(five, far, holds);
    lemma_mapped(far, |x: Value| low_of(x));
    lemma_both(five, five, holds);
    let low = super::values::mapped(just(far), |x: Value| low_of(x));
    assert(low == just(five));
    assert(both_of(just(five), just(far), holds) == only(Truth::False));
    assert(both_of(just(five), low, holds) == only(Truth::True));
    assert(read_constant(Type::Long, Type::Long, far) is None);
    assert(!unlike(Type::Int, Type::Long));
}

/// Known difference (#5624): beside an `int` on the left, a `real` constant
/// past an `int`'s range may be read as the nearest `int`, so
/// `int(2147483647) == 3000000000.5` may be true.
proof fn lemma_real_past_an_int(q: Asked, bits: u64)
    requires
        cast(Value::Real(bits), Kind::Int, None, Fraction::Cut) == Value::Int(3000000000),
    ensures
        nearest_int(Value::Real(bits)) == Value::Int(0x7fff_ffff),
        compared_to(
            q,
            "=="@,
            just(Value::Int(0x7fff_ffff)),
            Type::Int,
            just(Value::Real(bits)),
            Type::Real,
            Some(Value::Real(bits)),
        )(Ok(Truth::True)),
{
    lemma_operators();
    let top = Value::Int(0x7fff_ffff);
    lemma_compared(q, "=="@, top, Type::Int, top, Type::Int);
    lemma_equal_ints(q, 0x7fff_ffff, 0x7fff_ffff);
    assert(compared(q, "=="@, just(top), Type::Int, just(top), Type::Int)(Ok(Truth::True)));
}

/// The sides that [`right_as`] and [`left_as`] name are those that `brought`
/// converts, to those types.
proof fn lemma_sides_agree(q: Asked, equal: bool, a: Comes, ta: Type, b: Comes, tb: Type)
    ensures
        right_as(equal, ta, tb) matches Some(to) ==> brought(q, equal, a, ta, b, tb) == Some(
            (a, converted(q, b, tb, to)),
        ),
        left_as(equal, ta, tb) matches Some(to) ==> brought(q, equal, a, ta, b, tb) == Some(
            (converted(q, a, ta, to), b),
        ),
        !(right_as(equal, ta, tb) is Some && left_as(equal, ta, tb) is Some),
{
}

/// Wherever [`right_as`] names a type, [`compared_sides`] reads the right side's
/// constant; for `<` and its like as that type, and for `==` as it, but for a
/// `real` beside a `bool`, where `read_constant` reads nothing of a `bool`.
proof fn lemma_right_reading(op: Text, ta: Type, tb: Type, v: Value)
    ensures
        ({
            let equal = super::values::equality(op);
            let first = equal && !super::loose(ta) && ta != tb && !(ta == Type::Bool
                && super::whole_type(tb));
            let second = !equal && ((!super::loose(ta) && super::loose(tb)) || (super::number_type(
                ta,
            ) && tb == Type::Bool));
            &&& second ==> right_as(equal, ta, tb) == Some(
                if super::loose(tb) {
                    super::values::met(ta)
                } else {
                    Type::Long
                },
            )
            &&& right_as(equal, ta, tb) is Some ==> (first || second)
            &&& first && right_as(equal, ta, tb) is Some ==> (right_as(equal, ta, tb) == Some(
                super::values::met(ta),
            ) || (ta == Type::Real && tb == Type::Bool && read_constant(tb, Type::Real, v) is None
                && !(v is Missing)) || v is Missing)
        }),
{
}

/// As measured (`print … b=true == 2` and `D | where b == 2 or b == 0`), a
/// `bool` beside a number is the number it is: `true == 2` is false, read as
/// written or while translating, where the box of `==` and the row `bool::long`
/// answer as Kusto does.
proof fn lemma_true_is_not_two(q: Asked)
    requires
        by_row(q, "conversion"@, "bool::long"@, seq![just(Value::Bool(true))]) == just(
            Value::Int(1),
        ),
        !told_truth(by_box(q, "=="@, seq![just(Value::Bool(true)), just(Value::Int(2))]))(
            Ok(Truth::True),
        ),
    ensures
        ({
            let may = compared_sides(
                q,
                "=="@,
                just(Value::Bool(true)),
                Type::Bool,
                Some(Value::Bool(true)),
                just(Value::Int(2)),
                Type::Long,
                Some(Value::Int(2)),
            );
            may(Ok(Truth::False)) && !may(Ok(Truth::True))
        }),
{
    lemma_operators();
    reveal_strlit("bool");
    reveal_strlit("long");
    reveal_strlit("::");
    reveal_strlit("bool::long");
    assert(super::values::type_name(Type::Bool) + "::"@ + super::values::type_name(Type::Long)
        =~= "bool::long"@);
    let (one_, two) = (Value::Int(1), Value::Int(2));
    assert(converted(q, just(Value::Bool(true)), Type::Bool, Type::Long) == just(one_));
    assert(super::values::read_side(Type::Bool, Type::Long, Value::Bool(true)) == Some(one_));
    lemma_compared(q, "=="@, one_, Type::Long, two, Type::Long);
    lemma_equal_ints(q, 1, 2);
    let holds = |x: Value, y: Value| related(q, "=="@, one(x), one(y));
    lemma_both(one_, two, holds);
    assert(compared(q, "=="@, just(one_), Type::Long, just(two), Type::Long) == only(Truth::False));
    assert(right_as(true, Type::Bool, Type::Long) is None);
    assert(left_as(true, Type::Bool, Type::Long) == Some(Type::Long));
    assert(only(Truth::False)(Ok(Truth::False)));
}

/// `round(5)` is 5, and so is `round(5, 1+1)`, whose digits a computation
/// gives: neither null nor 6.
proof fn lemma_round_of_a_whole(q: Asked)
    ensures
        ({
            let five = Value::Int(5);
            let may = super::calls::rounded_whole(
                q,
                seq![just(five), just(Value::Int(2))],
                seq![Type::Long, Type::Long],
            );
            &&& super::calls::rounded_whole(q, seq![just(five)], seq![Type::Long]) == just(five)
            &&& may(Ok(five))
            &&& !may(Ok(Value::Missing))
            &&& !may(Ok(Value::Int(6)))
        }),
{
    let five = Value::Int(5);
    assert(just(Value::Int(2))(Ok::<Value, Stop>(Value::Int(2))));
    assert(one(Value::Int(2)) == Value::Int(2));
    assert(just(five)(Ok::<Value, Stop>(five)));
}

} // verus!
