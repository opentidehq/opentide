//! The meaning at cases measured on Splunk Enterprise 10.6.1. Each lemma says what
//! [`value`](super::value) or [`truth`](super::truth) gives for one expression over one
//! row, and that the answer Splunk did not give is not given, so a meaning that
//! allows everything, or the wrong thing, fails here.
//!
//! The rows are those of the measurement (#5244, T1 of the SPL plan): two events with
//! `n` 5 or x1, `z` 010, `o` 01, `s` aBc or 10, `l` of b, a, b, `m` of 1, 2, 3 or 4, and a
//! field `k` that `eval k=5` stored before. `gone` is never there. A lemma takes of the
//! row only the fields its expression reads, and of the expression only its shape.
//! Where a pattern is read, the lemma takes as given the matches it has, which is the
//! module's reading of a regular expression, not SPL's.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain::{Expr, Join, Says, Sign};
#[cfg(verus_keep_ghost)]
use super::super::{On, place_of, plain as as_splunk_has, read};
#[cfg(verus_keep_ghost)]
use super::operators::{bound, folded, joined_by, nothing, terms_joined};
#[cfg(verus_keep_ghost)]
use super::{Made, Ty, call_made, made, settled, truth, value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, two_to};
use vstd::prelude::*;

verus! {

// ---- The row and the expression
/// Whether a field of the row holds this.
spec fn holding(on: On, name: Text, v: Value) -> bool {
    !on.cols.elements.contains_key(name) && read(on, place_of(on.cols, name)) == v
}

/// A name without points.
spec fn names(e: Expr, name: Text) -> bool {
    e.says matches Says::Name(n) && n@ == name && !name.contains('.')
}

/// A text that is written.
spec fn writes(e: Expr, text: Text) -> bool {
    e.says matches Says::Text(t) && t@ == text
}

/// A number that is written.
spec fn numbers(e: Expr, text: Text) -> bool {
    e.says matches Says::Number(t) && t@ == text
}

/// `a join b`.
spec fn joins(e: Expr, a: Expr, join: Join, b: Expr) -> bool {
    e.says matches Says::Chain(first, rest) && *first == a && rest@.len() == 1 && rest@[0] == (
        join,
        b,
    )
}

/// `a join b join2 c`.
spec fn joins2(e: Expr, a: Expr, join: Join, b: Expr, join2: Join, c: Expr) -> bool {
    e.says matches Says::Chain(first, rest) && *first == a && rest@.len() == 2 && rest@[0] == (
        join,
        b,
    ) && rest@[1] == (join2, c)
}

/// `a sign b`.
spec fn compares(e: Expr, sign: Sign, a: Expr, b: Expr) -> bool {
    e.says matches Says::Compare(s, _, x, y) && s == sign && *x == a && *y == b
}

/// `-a`.
spec fn minus(e: Expr, a: Expr) -> bool {
    e.says matches Says::Minus(x) && *x == a
}

/// `NOT a`.
spec fn not(e: Expr, a: Expr) -> bool {
    e.says matches Says::Not(x) && *x == a
}

// ---- What the parts give
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_name(on: On, e: Expr, name: Text, v: Value)
    requires
        names(e, name),
        holding(on, name, v),
    ensures
        made(on, e) == (Made { v, ty: Ty::Field }),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_text(on: On, e: Expr, text: Text)
    requires
        writes(e, text),
    ensures
        made(on, e) == (Made { v: Value::Str(text), ty: Ty::Str }),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_number(on: On, e: Expr, text: Text, n: Value)
    requires
        numbers(e, text),
        read_number(text) == Some(n),
    ensures
        made(on, e) == (Made { v: n, ty: Ty::Num }),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_minus(on: On, e: Expr, a: Expr)
    requires
        minus(e, a),
    ensures
        made(on, e) == super::operators::negated(made(on, a)),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_compared(on: On, e: Expr, sign: Sign, a: Expr, b: Expr)
    requires
        compares(e, sign, a, b),
    ensures
        made(on, e) == (Made {
            v: super::operators::compared(sign, made(on, a), made(on, b)),
            ty: Ty::Bool,
        }),
{
}

/// `a join b` is the join of the two.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_joined(on: On, e: Expr, a: Expr, join: Join, b: Expr)
    requires
        joins(e, a, join, b),
    ensures
        made(on, e) == settled(on.cols, e, joined_by(join, made(on, a), made(on, b))),
{
    reveal_with_fuel(bound, 2);
    reveal_with_fuel(folded, 2);
    reveal_with_fuel(terms_joined, 2);
    match e.says {
        Says::Chain(_, rest) => {
            let parts = Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, made(on, rest@[i].1))
                    } else {
                        (Join::Point, nothing())
                    },
            );
            assert(parts[0] == (join, made(on, b)));
            assert(parts.skip(1).len() == 0);
            assert(parts.take(0).len() == 0);
            assert(parts.skip(0).len() == 1 && parts.skip(0)[0] == parts[0]);
            assert(parts.take(1).len() == 1 && parts.take(1)[0] == parts[0]);
            assert(parts.skip(0).skip(1).len() == 0);
            assert(parts.take(1).skip(1).len() == 0);
        },
        _ => {},
    }
}

/// `a j b k c`, where neither join binds tighter, is from the left.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_joined2(on: On, e: Expr, a: Expr, j: Join, b: Expr, k: Join, c: Expr)
    requires
        joins2(e, a, j, b, k, c),
        !super::operators::binds(j),
        !super::operators::binds(k),
    ensures
        made(on, e) == settled(
            on.cols,
            e,
            joined_by(k, joined_by(j, made(on, a), made(on, b)), made(on, c)),
        ),
{
    reveal_with_fuel(bound, 2);
    reveal_with_fuel(folded, 2);
    reveal_with_fuel(terms_joined, 3);
    match e.says {
        Says::Chain(_, rest) => {
            let parts = Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, made(on, rest@[i].1))
                    } else {
                        (Join::Point, nothing())
                    },
            );
            assert(parts[0] == (j, made(on, b)));
            assert(parts[1] == (k, made(on, c)));
            let after = parts.skip(0).skip(1);
            assert(parts.take(0).len() == 0);
            assert(parts.skip(0).len() == 2 && parts.skip(0)[0] == parts[0]);
            assert(after.len() == 1 && after[0] == parts[1]);
            assert(after.take(0).len() == 0);
            assert(after.skip(0).len() == 1 && after.skip(0)[0] == parts[1]);
            assert(after.skip(0).skip(1).len() == 0);
            assert(after.skip(0).skip(1).take(0).len() == 0);
        },
        _ => {},
    }
}

/// `a j b k c`, where `k` binds tighter and `j` does not: `b k c` first.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_joined2_tight(on: On, e: Expr, a: Expr, j: Join, b: Expr, k: Join, c: Expr)
    requires
        joins2(e, a, j, b, k, c),
        !super::operators::binds(j),
        super::operators::binds(k),
    ensures
        made(on, e) == settled(
            on.cols,
            e,
            joined_by(j, made(on, a), joined_by(k, made(on, b), made(on, c))),
        ),
{
    reveal_with_fuel(bound, 3);
    reveal_with_fuel(folded, 3);
    reveal_with_fuel(terms_joined, 3);
    match e.says {
        Says::Chain(_, rest) => {
            let parts = Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, made(on, rest@[i].1))
                    } else {
                        (Join::Point, nothing())
                    },
            );
            assert(parts[0] == (j, made(on, b)));
            assert(parts[1] == (k, made(on, c)));
            let after = parts.skip(0).skip(1);
            assert(parts.take(0).len() == 0);
            assert(parts.skip(0).len() == 2 && parts.skip(0)[0] == parts[0]);
            assert(after.len() == 1 && after[0] == parts[1]);
            assert(after.skip(1).len() == 0);
            assert(after.take(1).len() == 1 && after.take(1)[0] == parts[1]);
            assert(after.take(1).skip(1).len() == 0);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_not(on: On, e: Expr, a: Expr)
    requires
        not(e, a),
    ensures
        made(on, e) == super::operators::decided(!super::operators::holds(made(on, a))),
{
}

/// What is not a time nor a list is as it was once settled.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_settled(cols: super::super::Layout, e: Expr, m: Made)
    requires
        !(m.v is Time),
        !(m.v is List),
    ensures
        settled(cols, e, m) == m,
{
}

// ---- Texts and digits
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_digit(c: char)
    requires
        '0' <= c <= '9',
    ensures
        read_number(seq![c]) == Some(Value::Int((c as nat - 48) as int)),
        digits_value(seq![c]) == (c as nat - 48) as nat,
{
    let s = seq![c];
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(s.skip(1) =~= Seq::<char>::empty());
    assert(s.drop_last() =~= Seq::<char>::empty());
    assert(opentide_semantics::text::unsigned(s) == s);
    assert(leading(s) == 1);
    assert(opentide_semantics::text::is_exponent(s.skip(1)));
    assert(opentide_semantics::text::is_number(s));
}

/// A text that begins with no digit, sign or point is no number.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_no_number(s: Text)
    requires
        s.len() > 0,
        !('0' <= s[0] <= '9'),
        s[0] != '+' && s[0] != '-' && s[0] != '.',
    ensures
        read_number(s) is None,
{
    assert(opentide_semantics::text::unsigned(s) == s);
    assert(leading(s) == 0);
    assert(s.skip(0) =~= s);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_one()
    ensures
        read_number("1"@) == Some(Value::Int(1)),
{
    reveal_strlit("1");
    assert("1"@ =~= seq!['1']);
    lemma_digit('1');
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_five()
    ensures
        read_number("5"@) == Some(Value::Int(5)),
{
    reveal_strlit("5");
    assert("5"@ =~= seq!['5']);
    lemma_digit('5');
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_x1()
    ensures
        read_number("x1"@) is None,
{
    reveal_strlit("x1");
    lemma_no_number("x1"@);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_abc()
    ensures
        read_number("aBc"@) is None,
{
    reveal_strlit("aBc");
    lemma_no_number("aBc"@);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_a()
    ensures
        read_number("a"@) is None,
{
    reveal_strlit("a");
    lemma_no_number("a"@);
}

/// The text of a whole number below ten.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_int_text(n: int)
    requires
        0 <= n < 10,
    ensures
        opentide_semantics::json::as_text(Value::Int(n)) == Some(
            seq![opentide_semantics::text::digit(n)],
        ),
{
}

// ---- Numbers compared
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// Two whole numbers stand as their values do.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_ints_ordered(x: int, y: int)
    ensures
        opentide_semantics::value::keys(
            opentide_semantics::value::key(Value::Int(x)),
            opentide_semantics::value::key(Value::Int(y)),
        ) == opentide_semantics::value::numbers(x, y),
{
    let p = two_to(1074);
    lemma_two_to(1074);
    assert((x * p < y * p <==> x < y) && (x * p == y * p <==> x == y)) by (nonlinear_arith)
        requires
            p > 0,
    ;
}

// ---- The cases of `+` beside a number that is written
/// `n+1` with n x1 gives nothing (Splunk: no value, typeof Invalid): neither the
/// number 1 is added nor x11 put together.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn n_plus_one_of_a_word(on: On, e: Expr, n: Expr, one: Expr)
    requires
        joins(e, n, Join::Plus, one),
        names(n, "n"@),
        numbers(one, "1"@),
        holding(on, "n"@, Value::Str("x1"@)),
    ensures
        value(on, e) == Value::Missing,
        value(on, e) != Value::Str("x11"@),
{
    hide(made);
    hide(settled);
    lemma_name(on, n, "n"@, Value::Str("x1"@));
    lemma_one();
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_x1();
    lemma_joined(on, e, n, Join::Plus, one);
    lemma_settled(on.cols, e, nothing());
}

/// `n+1` with n 5 is 6.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn n_plus_one_of_a_number(on: On, e: Expr, n: Expr, one: Expr)
    requires
        joins(e, n, Join::Plus, one),
        names(n, "n"@),
        numbers(one, "1"@),
        holding(on, "n"@, Value::Str("5"@)),
    ensures
        value(on, e) == Value::Int(6),
{
    hide(made);
    hide(settled);
    lemma_name(on, n, "n"@, Value::Str("5"@));
    lemma_one();
    lemma_five();
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_joined(on, e, n, Join::Plus, one);
    lemma_settled(on.cols, e, Made { v: Value::Int(6), ty: Ty::Num });
}

/// `n+n` with n x1 is x1x1: two fields that are no numbers are put together.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_word_plus_itself(on: On, e: Expr, n: Expr, n2: Expr)
    requires
        joins(e, n, Join::Plus, n2),
        names(n, "n"@),
        names(n2, "n"@),
        holding(on, "n"@, Value::Str("x1"@)),
    ensures
        value(on, e) == Value::Str("x1x1"@),
{
    hide(made);
    hide(settled);
    reveal_strlit("x1");
    reveal_strlit("x1x1");
    lemma_name(on, n, "n"@, Value::Str("x1"@));
    lemma_name(on, n2, "n"@, Value::Str("x1"@));
    lemma_x1();
    lemma_joined(on, e, n, Join::Plus, n2);
    assert("x1"@ + "x1"@ =~= "x1x1"@);
    lemma_settled(on.cols, e, Made { v: Value::Str("x1x1"@), ty: Ty::Str });
}

/// Fault 2 of #5244: `k+"a"`, with k stored by `eval k=5`, is 5a: a stored number and
/// a text are put together as texts (Splunk: 5a).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_stored_number_plus_a_text(on: On, e: Expr, k: Expr, a: Expr)
    requires
        joins(e, k, Join::Plus, a),
        names(k, "k"@),
        writes(a, "a"@),
        holding(on, "k"@, Value::Int(5)),
    ensures
        value(on, e) == Value::Str("5a"@),
        value(on, e) != Value::Missing,
{
    hide(made);
    hide(settled);
    reveal_strlit("a");
    reveal_strlit("5a");
    lemma_name(on, k, "k"@, Value::Int(5));
    lemma_text(on, a, "a"@);
    lemma_a();
    lemma_int_text(5);
    assert(opentide_semantics::text::digit(5) == '5');
    assert(seq!['5'] + "a"@ =~= "5a"@);
    lemma_joined(on, e, k, Join::Plus, a);
    lemma_settled(on.cols, e, Made { v: Value::Str("5a"@), ty: Ty::Str });
}

/// A text and a field put together by `+`: `55`.
#[verifier::spinoff_prover]
proof fn lemma_five_and_five(a: Made, b: Made)
    requires
        a == (Made { v: Value::Str("5"@), ty: Ty::Str }),
        b == (Made { v: Value::Str("5"@), ty: Ty::Field }),
    ensures
        joined_by(Join::Plus, a, b) == (Made { v: Value::Str("55"@), ty: Ty::Str }),
{
    reveal_strlit("5");
    reveal_strlit("55");
    assert("5"@ + "5"@ =~= "55"@);
}

/// `"5"+n` with n x1 is 5x1, with n 5 it is 55: a written text is never a number, so
/// nothing is added (Splunk: 5x1 and 55).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_text_plus_a_field(on: On, e: Expr, five: Expr, n: Expr)
    requires
        joins(e, five, Join::Plus, n),
        writes(five, "5"@),
        names(n, "n"@),
        holding(on, "n"@, Value::Str("5"@)),
    ensures
        value(on, e) == Value::Str("55"@),
        value(on, e) != Value::Int(10),
{
    hide(made);
    hide(settled);
    hide(joined_by);
    lemma_text(on, five, "5"@);
    lemma_name(on, n, "n"@, Value::Str("5"@));
    lemma_joined(on, e, five, Join::Plus, n);
    lemma_five_and_five(made(on, five), made(on, n));
    lemma_settled(on.cols, e, Made { v: Value::Str("55"@), ty: Ty::Str });
}

/// `s."5"` with s aBc is aBc5.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_field_and_a_text_put_together(on: On, e: Expr, s: Expr, five: Expr)
    requires
        joins(e, s, Join::Point, five),
        names(s, "s"@),
        writes(five, "5"@),
        holding(on, "s"@, Value::Str("aBc"@)),
    ensures
        value(on, e) == Value::Str("aBc5"@),
{
    hide(made);
    hide(settled);
    reveal_strlit("aBc");
    reveal_strlit("5");
    reveal_strlit("aBc5");
    lemma_name(on, s, "s"@, Value::Str("aBc"@));
    lemma_text(on, five, "5"@);
    lemma_joined(on, e, s, Join::Point, five);
    assert("aBc"@ + "5"@ =~= "aBc5"@);
    lemma_settled(on.cols, e, Made { v: Value::Str("aBc5"@), ty: Ty::Str });
}

// ---- The other joins
/// Fault 4 of #5244: `7%-2` gives nothing: `%` by a negative number (Splunk: no value).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn modulo_by_a_negative(on: On, e: Expr, seven: Expr, m: Expr, two: Expr)
    requires
        joins(e, seven, Join::Modulo, m),
        numbers(seven, "7"@),
        minus(m, two),
        numbers(two, "2"@),
    ensures
        value(on, e) == Value::Missing,
        value(on, e) != Value::Int(1),
        value(on, e) != Value::Int(-1),
{
    hide(made);
    hide(settled);
    reveal_strlit("7");
    reveal_strlit("2");
    assert("7"@ =~= seq!['7']);
    assert("2"@ =~= seq!['2']);
    lemma_digit('7');
    lemma_digit('2');
    lemma_number(on, seven, "7"@, Value::Int(7));
    lemma_number(on, two, "2"@, Value::Int(2));
    lemma_minus(on, m, two);
    assert(made(on, m) == (Made { v: Value::Int(-2), ty: Ty::Num }));
    lemma_joined(on, e, seven, Join::Modulo, m);
    lemma_settled(on.cols, e, nothing());
}

/// `-7%2` is 1: the remainder of the floor (Splunk: 1).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn modulo_of_a_negative(on: On, e: Expr, m: Expr, seven: Expr, two: Expr)
    requires
        joins(e, m, Join::Modulo, two),
        minus(m, seven),
        numbers(seven, "7"@),
        numbers(two, "2"@),
    ensures
        value(on, e) == Value::Int(1),
{
    hide(made);
    hide(settled);
    reveal_strlit("7");
    reveal_strlit("2");
    assert("7"@ =~= seq!['7']);
    assert("2"@ =~= seq!['2']);
    lemma_digit('7');
    lemma_digit('2');
    lemma_number(on, seven, "7"@, Value::Int(7));
    lemma_number(on, two, "2"@, Value::Int(2));
    lemma_minus(on, m, seven);
    assert(made(on, m) == (Made { v: Value::Int(-7), ty: Ty::Num }));
    lemma_joined(on, e, m, Join::Modulo, two);
    assert(opentide_semantics::number::down(-7, 2) == -4);
    lemma_settled(on.cols, e, Made { v: Value::Int(1), ty: Ty::Num });
}

/// `-s` with s aBc gives nothing, with s 10 it is -10 (Splunk: no value, and -10).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn minus_of_a_word(on: On, e: Expr, s: Expr)
    requires
        minus(e, s),
        names(s, "s"@),
        holding(on, "s"@, Value::Str("aBc"@)),
    ensures
        value(on, e) == Value::Missing,
{
    hide(made);
    hide(settled);
    lemma_name(on, s, "s"@, Value::Str("aBc"@));
    lemma_abc();
    lemma_minus(on, e, s);
}

/// `10-2-3` is 5: from the left (Splunk: 5).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn minus_from_the_left(on: On, e: Expr, ten: Expr, two: Expr, three: Expr)
    requires
        joins2(e, ten, Join::Minus, two, Join::Minus, three),
        numbers(ten, "10"@),
        numbers(two, "2"@),
        numbers(three, "3"@),
    ensures
        value(on, e) == Value::Int(5),
        value(on, e) != Value::Int(11),
{
    hide(made);
    hide(settled);
    reveal_strlit("10");
    reveal_strlit("2");
    reveal_strlit("3");
    assert("2"@ =~= seq!['2']);
    assert("3"@ =~= seq!['3']);
    lemma_digit('2');
    lemma_digit('3');
    lemma_ten();
    lemma_number(on, ten, "10"@, Value::Int(10));
    lemma_number(on, two, "2"@, Value::Int(2));
    lemma_number(on, three, "3"@, Value::Int(3));
    lemma_joined2(on, e, ten, Join::Minus, two, Join::Minus, three);
    lemma_settled(on.cols, e, Made { v: Value::Int(5), ty: Ty::Num });
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_ten()
    ensures
        read_number("10"@) == Some(Value::Int(10)),
{
    reveal_strlit("10");
    let s = "10"@;
    assert(s =~= seq!['1', '0']);
    reveal_with_fuel(leading, 3);
    reveal_with_fuel(digits_value, 3);
    assert(s.skip(1) =~= seq!['0']);
    assert(s.skip(1).skip(1) =~= Seq::<char>::empty());
    assert(s.skip(2) =~= Seq::<char>::empty());
    assert(s.drop_last() =~= seq!['1']);
    assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    assert(opentide_semantics::text::unsigned(s) == s);
    assert(leading(s) == 2);
    assert(opentide_semantics::text::is_exponent(s.skip(2)));
    assert(opentide_semantics::text::is_number(s));
    assert(digits_value(s) == 10);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_zero_ten()
    ensures
        read_number("010"@) == Some(Value::Int(10)),
{
    reveal_strlit("010");
    let s = "010"@;
    assert(s =~= seq!['0', '1', '0']);
    reveal_with_fuel(leading, 4);
    reveal_with_fuel(digits_value, 4);
    assert(s.skip(1) =~= seq!['1', '0']);
    assert(s.skip(1).skip(1) =~= seq!['0']);
    assert(s.skip(1).skip(1).skip(1) =~= Seq::<char>::empty());
    assert(s.skip(3) =~= Seq::<char>::empty());
    assert(s.drop_last() =~= seq!['0', '1']);
    assert(seq!['0', '1'].drop_last() =~= seq!['0']);
    assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
    assert(opentide_semantics::text::unsigned(s) == s);
    assert(leading(s) == 3);
    assert(opentide_semantics::text::is_exponent(s.skip(3)));
    assert(opentide_semantics::text::is_number(s));
    assert(digits_value(s) == 10);
}

// ---- Comparisons
/// `k<"10"`, with k stored by `eval k=5`, is false: a stored number and a text compare
/// as texts (Splunk: false), where as numbers it would be true.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_stored_number_below_a_text(on: On, e: Expr, k: Expr, ten: Expr)
    requires
        compares(e, Sign::Lt, k, ten),
        names(k, "k"@),
        writes(ten, "10"@),
        holding(on, "k"@, Value::Int(5)),
    ensures
        truth(on, e) == false,
        value(on, e) == Value::Bool(false),
{
    hide(made);
    hide(settled);
    reveal_strlit("10");
    lemma_name(on, k, "k"@, Value::Int(5));
    lemma_text(on, ten, "10"@);
    lemma_compared(on, e, Sign::Lt, k, ten);
    lemma_int_text(5);
    assert(opentide_semantics::text::digit(5) == '5');
    let (x, y) = (seq!['5'], "10"@);
    assert(y =~= seq!['1', '0']);
    assert(opentide_semantics::value::texts(x, y) is After);
}

/// `z<9` with z 010 is false: a field that reads as a number beside a number that is
/// written compares as numbers (Splunk: false); as texts it would be true.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_field_below_a_number(on: On, e: Expr, z: Expr, nine: Expr)
    requires
        compares(e, Sign::Lt, z, nine),
        names(z, "z"@),
        numbers(nine, "9"@),
        holding(on, "z"@, Value::Str("010"@)),
    ensures
        value(on, e) == Value::Bool(false),
{
    hide(made);
    hide(settled);
    reveal_strlit("9");
    reveal_strlit("010");
    assert("9"@ =~= seq!['9']);
    lemma_digit('9');
    lemma_name(on, z, "z"@, Value::Str("010"@));
    lemma_number(on, nine, "9"@, Value::Int(9));
    lemma_compared(on, e, Sign::Lt, z, nine);
    lemma_zero_ten();
    lemma_ints_ordered(10, 9);
}

/// `NOT gone=1` holds: `NOT` takes an undecided condition as false (Splunk: `where NOT
/// gone=1` keeps both events).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn not_of_undecided(on: On, e: Expr, c: Expr, g: Expr, one: Expr)
    requires
        not(e, c),
        compares(c, Sign::Eq, g, one),
        names(g, "gone"@),
        numbers(one, "1"@),
        holding(on, "gone"@, Value::Missing),
    ensures
        truth(on, e),
{
    hide(made);
    hide(settled);
    lemma_name(on, g, "gone"@, Value::Missing);
    lemma_one();
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_compared(on, c, Sign::Eq, g, one);
    lemma_not(on, e, c);
    assert(made(on, c).v == Value::Missing);
}

/// Which file a call is looked up in.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_dispatch(on: On, name: Text, args: Seq<Made>, written: Seq<Expr>)
    requires
        args.len() == written.len(),
    ensures
        super::super::calls::texts::is_one(name) ==> super::super::calls::given(
            on,
            name,
            args,
            written,
        ) == super::super::calls::texts::given(name, args, written),
        !super::super::calls::texts::is_one(name) && super::super::calls::lists::is_one(name)
            ==> super::super::calls::given(on, name, args, written)
            == super::super::calls::lists::given(name, args, written),
        !super::super::calls::texts::is_one(name) && !super::super::calls::lists::is_one(name)
            && super::super::calls::conditions::is_one(name) ==> super::super::calls::given(
            on,
            name,
            args,
            written,
        ) == super::super::calls::conditions::given(name, args, written),
        !super::super::calls::texts::is_one(name) && !super::super::calls::lists::is_one(name)
            && !super::super::calls::conditions::is_one(name)
            && super::super::calls::numbers::is_one(name) ==> super::super::calls::given(
            on,
            name,
            args,
            written,
        ) == super::super::calls::numbers::given(name, args, written),
{
    hide(super::super::calls::texts::given);
    hide(super::super::calls::lists::given);
    hide(super::super::calls::conditions::given);
    hide(super::super::calls::numbers::given);
    hide(super::super::calls::times::given);
    reveal(super::super::calls::given);
}

// ---- Calls
/// `name(a)`.
spec fn calls1(e: Expr, name: Text, a: Expr) -> bool {
    e.says matches Says::Call(n, ps) && n@ == name && ps@ == seq![a]
}

/// `name(a, b)`.
spec fn calls2(e: Expr, name: Text, a: Expr, b: Expr) -> bool {
    e.says matches Says::Call(n, ps) && n@ == name && ps@ == seq![a, b]
}

/// `name(a, b, c)`.
spec fn calls3(e: Expr, name: Text, a: Expr, b: Expr, c: Expr) -> bool {
    e.says matches Says::Call(n, ps) && n@ == name && ps@ == seq![a, b, c]
}

/// What a call gives, by the values of its arguments as they stand.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_called(on: On, e: Expr, name: Text, written: Seq<Expr>)
    requires
        e.says matches Says::Call(n, ps) && n@ == name && ps@ == written,
        name != "mvfilter"@,
        name != "mvmap"@,
    ensures
        made(on, e) == settled(on.cols, e, call_made(on, name, super::parts_made(on, e), written)),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::operators::compared);
    hide(super::operators::among);
    hide(super::operators::chained);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::known);
    hide(super::typing::checked);
    hide(settled);
    hide(call_made);
    hide(super::one_field);
    hide(super::named);
    hide(super::values_of);
    hide(super::inside);
    hide(super::gathered);
    hide(super::flattened);
    hide(super::first_type);
    hide(super::mapped);
    assert(made(on, e) == settled(on.cols, e, super::call_of(on, e)));
    assert(super::call_of(on, e) == call_made(on, name, super::parts_made(on, e), written));
}

/// The value of an argument at its place.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_part(on: On, e: Expr, written: Seq<Expr>, i: int)
    requires
        e.says matches Says::Call(_, ps) && ps@ == written,
        0 <= i < written.len(),
    ensures
        super::parts_made(on, e).len() == written.len(),
        super::parts_made(on, e)[i] == made(on, written[i]),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::operators::compared);
    hide(super::operators::among);
    hide(super::operators::chained);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::known);
    hide(super::typing::checked);
    hide(settled);
    hide(call_made);
    hide(super::one_field);
    hide(super::named);
    hide(super::values_of);
    hide(super::inside);
    hide(super::gathered);
    hide(super::flattened);
    hide(super::first_type);
    hide(super::mapped);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_call1(on: On, e: Expr, name: Text, a: Expr)
    requires
        calls1(e, name, a),
        name != "mvfilter"@,
        name != "mvmap"@,
    ensures
        made(on, e) == settled(on.cols, e, call_made(on, name, seq![made(on, a)], seq![a])),
{
    hide(made);
    hide(settled);
    hide(call_made);
    hide(super::parts_made);
    let written = seq![a];
    lemma_called(on, e, name, written);
    lemma_part(on, e, written, 0);
    assert(super::parts_made(on, e) =~= seq![made(on, a)]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_call2(on: On, e: Expr, name: Text, a: Expr, b: Expr)
    requires
        calls2(e, name, a, b),
        name != "mvfilter"@,
        name != "mvmap"@,
    ensures
        made(on, e) == settled(
            on.cols,
            e,
            call_made(on, name, seq![made(on, a), made(on, b)], seq![a, b]),
        ),
{
    hide(made);
    hide(settled);
    hide(call_made);
    hide(super::parts_made);
    let written = seq![a, b];
    lemma_called(on, e, name, written);
    lemma_part(on, e, written, 0);
    lemma_part(on, e, written, 1);
    assert(super::parts_made(on, e) =~= seq![made(on, a), made(on, b)]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_call3(on: On, e: Expr, name: Text, a: Expr, b: Expr, c: Expr)
    requires
        calls3(e, name, a, b, c),
        name != "mvfilter"@,
        name != "mvmap"@,
    ensures
        made(on, e) == settled(
            on.cols,
            e,
            call_made(on, name, seq![made(on, a), made(on, b), made(on, c)], seq![a, b, c]),
        ),
{
    hide(made);
    hide(settled);
    hide(call_made);
    hide(super::parts_made);
    let written = seq![a, b, c];
    lemma_called(on, e, name, written);
    lemma_part(on, e, written, 0);
    lemma_part(on, e, written, 1);
    lemma_part(on, e, written, 2);
    assert(super::parts_made(on, e) =~= seq![made(on, a), made(on, b), made(on, c)]);
}

/// A list without times is as it was once settled.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_settled_list(cols: super::super::Layout, e: Expr, m: Made)
    requires
        m.v is List,
        forall|i: int| 0 <= i < m.v->List_0.len() ==> !(#[trigger] m.v->List_0[i] is Time),
    ensures
        settled(cols, e, m) == m,
{
    let items = m.v->List_0;
    assert(items.map_values(|v: Value| as_splunk_has(v)) =~= items);
}

/// A part of a pattern that holds a character is found only where that is.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_held_char(s: Text, v: Text, i: int)
    requires
        0 <= i < v.len(),
        !s.contains(v[i]),
    ensures
        !opentide_semantics::text::contains(s, v),
{
    if opentide_semantics::text::contains(s, v) {
        let at = choose|at: int|
            0 <= at <= s.len() && opentide_semantics::text::starts(#[trigger] s.skip(at), v);
        assert(s.skip(at).take(v.len() as int)[i] == v[i]);
        assert(s[at + i] == v[i]);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_zero()
    ensures
        read_number("0"@) == Some(Value::Int(0)),
{
    reveal_strlit("0");
    assert("0"@ =~= seq!['0']);
    lemma_digit('0');
}

/// `mvindex(x, 0)` of several values is the first, as a text that is made.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvindex_first(on: On, e: Expr, x: Expr, zero: Expr, items: Seq<Value>)
    requires
        calls2(e, "mvindex"@, x, zero),
        numbers(zero, "0"@),
        made(on, x) == (Made { v: Value::List(items), ty: Ty::Field }),
        items.len() >= 2,
        items[0] is Str,
    ensures
        made(on, e) == (Made { v: items[0], ty: Ty::Str }),
{
    hide(super::super::calls::lists::count);
    hide(super::super::calls::lists::join);
    hide(super::super::calls::lists::all_values);
    hide(super::super::calls::lists::in_order);
    hide(super::super::calls::lists::once_each);
    hide(super::super::calls::lists::zipped);
    hide(super::super::calls::lists::found_at);
    hide(super::super::calls::lists::splits);
    hide(super::super::calls::lists::elements);
    hide(made);
    hide(settled);
    lemma_mvindex();
    lemma_zero();
    lemma_number(on, zero, "0"@, Value::Int(0));
    lemma_call2(on, e, "mvindex"@, x, zero);
    lemma_dispatch(on, "mvindex"@, seq![made(on, x), made(on, zero)], seq![x, zero]);
    reveal_strlit("mvindex");
    lemma_settled(on.cols, e, Made { v: items[0], ty: Ty::Str });
}

/// `mvindex(x, 0)` of one value is that value, with its type.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvindex_one(on: On, e: Expr, x: Expr, zero: Expr, v: Value)
    requires
        calls2(e, "mvindex"@, x, zero),
        numbers(zero, "0"@),
        made(on, x) == (Made { v, ty: Ty::Field }),
        v is Str,
    ensures
        made(on, e) == (Made { v, ty: Ty::Field }),
{
    hide(super::super::calls::lists::count);
    hide(super::super::calls::lists::join);
    hide(super::super::calls::lists::all_values);
    hide(super::super::calls::lists::in_order);
    hide(super::super::calls::lists::once_each);
    hide(super::super::calls::lists::zipped);
    hide(super::super::calls::lists::found_at);
    hide(super::super::calls::lists::splits);
    hide(super::super::calls::lists::elements);
    hide(made);
    hide(settled);
    lemma_mvindex();
    lemma_zero();
    lemma_number(on, zero, "0"@, Value::Int(0));
    lemma_call2(on, e, "mvindex"@, x, zero);
    lemma_dispatch(on, "mvindex"@, seq![made(on, x), made(on, zero)], seq![x, zero]);
    reveal_strlit("mvindex");
    lemma_settled(on.cols, e, Made { v, ty: Ty::Field });
}

/// The values of `m`, 1, 2, 3.
spec fn one_two_three() -> Seq<Value> {
    seq![Value::Str("1"@), Value::Str("2"@), Value::Str("3"@)]
}

/// The values of `l`, b, a, b.
spec fn b_a_b() -> Seq<Value> {
    seq![Value::Str("b"@), Value::Str("a"@), Value::Str("b"@)]
}

/// Fault 3 of #5244: `isnum(mvindex(m,0))` with m of 1, 2, 3 is false: one of several
/// values is a text that is made (Splunk: false, and typeof String).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn isnum_of_one_of_several(on: On, e: Expr, x: Expr, m: Expr, zero: Expr)
    requires
        calls1(e, "isnum"@, x),
        calls2(x, "mvindex"@, m, zero),
        names(m, "m"@),
        numbers(zero, "0"@),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        value(on, e) == Value::Bool(false),
        value(on, e) != Value::Bool(true),
{
    hide(made);
    hide(settled);
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_mvindex_first(on, x, m, zero, one_two_three());
    lemma_isnum();
    lemma_call1(on, e, "isnum"@, x);
    lemma_dispatch(on, "isnum"@, seq![made(on, x)], seq![x]);
    reveal_strlit("isnum");
    lemma_settled(on.cols, e, Made { v: Value::Bool(false), ty: Ty::Bool });
}

/// `isnum(mvindex(m,0))` with m 4 is true: one value is as it was (Splunk: true).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn isnum_of_the_one_value(on: On, e: Expr, x: Expr, m: Expr, zero: Expr)
    requires
        calls1(e, "isnum"@, x),
        calls2(x, "mvindex"@, m, zero),
        names(m, "m"@),
        numbers(zero, "0"@),
        holding(on, "m"@, Value::Str("4"@)),
    ensures
        value(on, e) == Value::Bool(true),
{
    hide(made);
    hide(settled);
    reveal_strlit("4");
    assert("4"@ =~= seq!['4']);
    lemma_digit('4');
    lemma_name(on, m, "m"@, Value::Str("4"@));
    lemma_mvindex_one(on, x, m, zero, Value::Str("4"@));
    lemma_isnum();
    lemma_call1(on, e, "isnum"@, x);
    lemma_dispatch(on, "isnum"@, seq![made(on, x)], seq![x]);
    reveal_strlit("isnum");
    lemma_settled(on.cols, e, Made { v: Value::Bool(true), ty: Ty::Bool });
}

/// Fault 3 of #5244: `s+mvindex(m,0)` with s aBc is aBc1 (Splunk: aBc1).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_field_plus_one_of_several(on: On, e: Expr, s: Expr, x: Expr, m: Expr, zero: Expr)
    requires
        joins(e, s, Join::Plus, x),
        names(s, "s"@),
        calls2(x, "mvindex"@, m, zero),
        names(m, "m"@),
        numbers(zero, "0"@),
        holding(on, "s"@, Value::Str("aBc"@)),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        value(on, e) == Value::Str("aBc1"@),
{
    hide(made);
    hide(settled);
    reveal_strlit("aBc");
    reveal_strlit("1");
    reveal_strlit("aBc1");
    lemma_name(on, s, "s"@, Value::Str("aBc"@));
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_mvindex_first(on, x, m, zero, one_two_three());
    lemma_abc();
    lemma_joined(on, e, s, Join::Plus, x);
    assert("aBc"@ + "1"@ =~= "aBc1"@);
    lemma_settled(on.cols, e, Made { v: Value::Str("aBc1"@), ty: Ty::Str });
}

// ---- Numbers
/// The names of `numbers.rs` before the bits and `min`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_number_names()
    ensures
        super::super::calls::numbers::real_named("bit_and"@) is None,
        super::super::calls::numbers::real_named("min"@) is None,
        super::super::calls::numbers::real_named("max"@) is None,
{
    reveal_strlit("bit_and");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("ln");
    reveal_strlit("sqrt");
    reveal_strlit("sin");
    reveal_strlit("cos");
    reveal_strlit("tan");
    reveal_strlit("asin");
    reveal_strlit("acos");
    reveal_strlit("atan");
}

/// `6` and `3` are those numbers.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_six_and_three(on: On, six: Expr, three: Expr)
    requires
        numbers(six, "6"@),
        numbers(three, "3"@),
    ensures
        made(on, six) == (Made { v: Value::Int(6), ty: Ty::Num }),
        made(on, three) == (Made { v: Value::Int(3), ty: Ty::Num }),
{
    hide(settled);
    reveal_strlit("6");
    reveal_strlit("3");
    assert("6"@ =~= seq!['6']);
    assert("3"@ =~= seq!['3']);
    lemma_digit('6');
    lemma_digit('3');
    lemma_number(on, six, "6"@, Value::Int(6));
    lemma_number(on, three, "3"@, Value::Int(3));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_given_bits_of_two_numbers(on: On, e: Expr, six: Expr, three: Expr)
    requires
        calls2(e, "bit_and"@, six, three),
        numbers(six, "6"@),
        numbers(three, "3"@),
    ensures
        (super::super::calls::given(
            on,
            "bit_and"@,
            seq![made(on, six), made(on, three)],
            seq![six, three],
        ) == Some(Made { v: Value::Int(2), ty: Ty::Num })),
{
    hide(made);
    hide(settled);
    hide(super::super::calls::numbers::to_number);
    hide(super::super::calls::numbers::rounded_to);
    hide(super::super::calls::numbers::kept);
    hide(super::super::calls::numbers::of_doubles);
    hide(super::super::calls::numbers::extreme_of);
    lemma_six_and_three(on, six, three);
    lemma_bit_and();
    lemma_number_names();
    lemma_dispatch(on, "bit_and"@, seq![made(on, six), made(on, three)], seq![six, three]);
    reveal_strlit("bit_and");
    reveal_strlit("tonumber");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("atan2");
    reveal_strlit("log");
    reveal_strlit("pi");
    reveal_strlit("min");
    reveal_strlit("max");
    assert((6i64 & 3i64) == 2i64) by (bit_vector);

}

/// `bit_and(6,3)` is 2 (Splunk: 2).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn bits_of_two_numbers(on: On, e: Expr, six: Expr, three: Expr)
    requires
        calls2(e, "bit_and"@, six, three),
        numbers(six, "6"@),
        numbers(three, "3"@),
    ensures
        value(on, e) == Value::Int(2),
{
    hide(made);
    hide(settled);
    reveal_strlit("6");
    reveal_strlit("3");
    assert("6"@ =~= seq!['6']);
    assert("3"@ =~= seq!['3']);
    lemma_digit('6');
    lemma_digit('3');
    lemma_number(on, six, "6"@, Value::Int(6));
    lemma_number(on, three, "3"@, Value::Int(3));
    lemma_bit_and();
    lemma_number_names();
    lemma_call2(on, e, "bit_and"@, six, three);
    lemma_given_bits_of_two_numbers(on, e, six, three);
    lemma_settled(on.cols, e, Made { v: Value::Int(2), ty: Ty::Num });
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_given_max_of_two_texts(on: On, e: Expr, nine: Expr, ten: Expr)
    requires
        calls2(e, "max"@, nine, ten),
        writes(nine, "9"@),
        writes(ten, "10"@),
    ensures
        (super::super::calls::given(
            on,
            "max"@,
            seq![made(on, nine), made(on, ten)],
            seq![nine, ten],
        ) == Some(Made { v: Value::Str("9"@), ty: Ty::Str })),
{
    hide(made);
    hide(settled);
    hide(super::super::calls::numbers::to_number);
    hide(super::super::calls::numbers::rounded_to);
    hide(super::super::calls::numbers::kept);
    hide(super::super::calls::numbers::of_doubles);
    hide(super::super::calls::numbers::bitwise);
    reveal_strlit("9");
    reveal_strlit("10");
    lemma_text(on, nine, "9"@);
    lemma_text(on, ten, "10"@);
    lemma_max();
    lemma_number_names();
    lemma_dispatch(on, "max"@, seq![made(on, nine), made(on, ten)], seq![nine, ten]);
    reveal_strlit("tonumber");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("atan2");
    reveal_strlit("log");
    reveal_strlit("pi");
    reveal_strlit("min");
    reveal_strlit("max");
    let args = seq![made(on, nine), made(on, ten)];
    reveal_with_fuel(super::super::calls::numbers::candidates, 3);
    reveal_with_fuel(super::super::calls::numbers::best, 2);
    assert(args.skip(1).skip(1) =~= Seq::<Made>::empty());
    assert(super::super::calls::numbers::candidates(args) =~= args);
    assert(args.drop_last() =~= seq![args[0]]);
    assert(super::super::calls::text_in(Value::Str("10"@)) == "10"@);
    assert(super::super::calls::text_in(Value::Str("9"@)) == "9"@);
    assert(opentide_semantics::value::texts("10"@, "9"@) is Before);

}

/// Fault 7 of #5244: `max("9","10")` is 9: written texts sort as texts (Splunk: 9).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn max_of_two_texts(on: On, e: Expr, nine: Expr, ten: Expr)
    requires
        calls2(e, "max"@, nine, ten),
        writes(nine, "9"@),
        writes(ten, "10"@),
    ensures
        value(on, e) == Value::Str("9"@),
        value(on, e) != Value::Str("10"@),
{
    hide(made);
    hide(settled);
    reveal_strlit("9");
    reveal_strlit("10");
    lemma_text(on, nine, "9"@);
    lemma_text(on, ten, "10"@);
    lemma_max();
    lemma_number_names();
    lemma_call2(on, e, "max"@, nine, ten);
    lemma_given_max_of_two_texts(on, e, nine, ten);
    lemma_settled(on.cols, e, Made { v: Value::Str("9"@), ty: Ty::Str });
}

/// Open point 1 of #5728: `min(_time)` is a number of seconds, never a time (Splunk:
/// 1767225600, typeof Number).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn min_of_the_time(on: On, e: Expr, t: Expr, at: int)
    requires
        calls1(e, "min"@, t),
        names(t, "_time"@),
        holding(on, "_time"@, Value::Time(at)),
    ensures
        !(value(on, e) is Time),
{
    hide(made);
    hide(settled);
    lemma_name(on, t, "_time"@, Value::Time(at));
    lemma_min();
    lemma_number_names();
    lemma_call1(on, e, "min"@, t);
    lemma_dispatch(on, "min"@, seq![made(on, t)], seq![t]);
    reveal_strlit("tonumber");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("atan2");
    reveal_strlit("log");
    reveal_strlit("pi");
    reveal_strlit("min");
    let args = seq![made(on, t)];
    reveal_with_fuel(super::super::calls::numbers::candidates, 2);
    reveal_with_fuel(super::super::calls::numbers::best, 1);
    assert(args.skip(1) =~= Seq::<Made>::empty());
    assert(super::super::calls::numbers::candidates(args) =~= args);
    let r = as_splunk_has(Value::Time(at));
    assert(!(r is Time) && !(r is List));
    lemma_settled(on.cols, e, Made { v: r, ty: Ty::Field });
}

// ---- The functions that choose
/// What `chosen` gives for `isnull` and `nullif`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_chosen_names()
    ensures
        forall|args: Seq<Made>|
            args.len() == 1 ==> #[trigger] super::chosen("isnull"@, args) == Some(
                super::operators::decided(!super::operators::some(args[0].v)),
            ),
        forall|args: Seq<Made>|
            args.len() == 2 ==> #[trigger] super::chosen("nullif"@, args) == Some(
                super::unless_equal(args[0], args[1]),
            ),
        "isnull"@ != "mvfilter"@,
        "isnull"@ != "mvmap"@,
        "nullif"@ != "mvfilter"@,
        "nullif"@ != "mvmap"@,
{
    reveal_strlit("if");
    reveal_strlit("case");
    reveal_strlit("validate");
    reveal_strlit("coalesce");
    reveal_strlit("ifnull");
    reveal_strlit("nullif");
    reveal_strlit("null");
    reveal_strlit("true");
    reveal_strlit("false");
    reveal_strlit("isnull");
    reveal_strlit("isnotnull");
    reveal_strlit("mvfilter");
    reveal_strlit("mvmap");
}

/// Fault 6 of #5244: `isnull(n=5)` with n x1 is true: a comparison that is undecided is
/// nothing (Splunk: true); with n 5 it is false.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn isnull_of_undecided(on: On, e: Expr, c: Expr, n: Expr, five: Expr)
    requires
        calls1(e, "isnull"@, c),
        compares(c, Sign::Eq, n, five),
        names(n, "n"@),
        numbers(five, "5"@),
        holding(on, "n"@, Value::Str("x1"@)),
    ensures
        value(on, e) == Value::Bool(true),
{
    hide(made);
    hide(settled);
    lemma_name(on, n, "n"@, Value::Str("x1"@));
    lemma_five();
    lemma_x1();
    lemma_number(on, five, "5"@, Value::Int(5));
    lemma_compared(on, c, Sign::Eq, n, five);
    assert(made(on, c).v == Value::Missing);
    lemma_chosen_names();
    lemma_call1(on, e, "isnull"@, c);
    assert(super::chosen("isnull"@, seq![made(on, c)]) is Some);
    lemma_settled(on.cols, e, super::operators::decided(true));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn isnull_of_decided(on: On, e: Expr, c: Expr, n: Expr, five: Expr)
    requires
        calls1(e, "isnull"@, c),
        compares(c, Sign::Eq, n, five),
        names(n, "n"@),
        numbers(five, "5"@),
        holding(on, "n"@, Value::Str("5"@)),
    ensures
        value(on, e) == Value::Bool(false),
{
    hide(made);
    hide(settled);
    lemma_name(on, n, "n"@, Value::Str("5"@));
    lemma_five();
    lemma_number(on, five, "5"@, Value::Int(5));
    lemma_compared(on, c, Sign::Eq, n, five);
    lemma_ints_ordered(5, 5);
    assert(made(on, c).v == Value::Bool(true));
    lemma_chosen_names();
    lemma_call1(on, e, "isnull"@, c);
    assert(super::chosen("isnull"@, seq![made(on, c)]) is Some);
    lemma_settled(on.cols, e, super::operators::decided(false));
}

/// A number that is written is not equal to a text that is written, so `nullif` keeps it.
proof fn lemma_nullif_keeps_a_number(five: Made, t: Made)
    requires
        five == (Made { v: Value::Int(5), ty: Ty::Num }),
        t == (Made { v: Value::Str("5"@), ty: Ty::Str }),
    ensures
        super::chosen("nullif"@, seq![five, t]) == Some(five),
{
    hide(super::operators::as_numbers);
    hide(super::operators::as_texts);
    hide(super::paired);
    hide(super::first_there);
    lemma_chosen_names();
}

/// Fault 8 of #5244: `nullif(5,"5")` is 5: a number and a written text are never equal
/// (Splunk: 5).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn nullif_of_a_number_and_a_text(on: On, e: Expr, five: Expr, t: Expr)
    requires
        calls2(e, "nullif"@, five, t),
        numbers(five, "5"@),
        writes(t, "5"@),
    ensures
        value(on, e) == Value::Int(5),
        value(on, e) != Value::Missing,
{
    hide(made);
    hide(settled);
    lemma_five();
    lemma_number(on, five, "5"@, Value::Int(5));
    lemma_text(on, t, "5"@);
    lemma_chosen_names();
    lemma_call2(on, e, "nullif"@, five, t);
    lemma_nullif_keeps_a_number(made(on, five), made(on, t));
    lemma_settled(on.cols, e, Made { v: Value::Int(5), ty: Ty::Num });
}

/// `nullif` gives a list beside a text as it is.
#[verifier::spinoff_prover]
proof fn lemma_nullif_keeps_a_list(l: Made, b: Made)
    requires
        l == (Made { v: Value::List(b_a_b()), ty: Ty::Field }),
        b == (Made { v: Value::Str("b"@), ty: Ty::Str }),
    ensures
        super::chosen("nullif"@, seq![l, b]) == Some(l),
{
    hide(super::operators::compared);
    hide(super::paired);
    hide(super::first_there);
    lemma_chosen_names();
}

/// Fault 8 of #5244: `nullif(l,"b")` keeps the list b, a, b: a list and one value are
/// never equal (Splunk: b, a, b).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn nullif_of_a_list_and_a_value(on: On, e: Expr, l: Expr, b: Expr)
    requires
        calls2(e, "nullif"@, l, b),
        names(l, "l"@),
        writes(b, "b"@),
        holding(on, "l"@, Value::List(b_a_b())),
    ensures
        value(on, e) == Value::List(b_a_b()),
{
    hide(made);
    hide(settled);
    hide(super::unless_equal);
    lemma_name(on, l, "l"@, Value::List(b_a_b()));
    lemma_text(on, b, "b"@);
    lemma_chosen_names();
    lemma_call2(on, e, "nullif"@, l, b);
    lemma_nullif_keeps_a_list(made(on, l), made(on, b));
    lemma_settled_list(on.cols, e, Made { v: Value::List(b_a_b()), ty: Ty::Field });
}

/// No part that Splunk reads anew is in `(b)`: each holds a character it has not.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_b_is_read()
    ensures
        !super::super::calls::texts::read_anew("(b)"@),
        !super::super::calls::lists::beyond_ascii_case("(b)"@, "abc"@),
{
    reveal_strlit("(b)");
    reveal_strlit("abc");
    let pattern = "(b)"@;
    // No part that is read anew is in the pattern: each holds a character it has not.
    reveal_strlit("(?<=");
    reveal_strlit("(?<!");
    reveal_strlit("\\b");
    reveal_strlit("\\B");
    reveal_strlit("\\A");
    reveal_strlit("\\G");
    reveal_strlit("\\K");
    reveal_strlit("*?");
    reveal_strlit("??");
    reveal_strlit("}?");
    reveal_strlit("(?!$");
    reveal_strlit("(|");
    reveal_strlit("(?:|");
    reveal_strlit("||");
    reveal_strlit("|");
    reveal_strlit("(?=");
    reveal_strlit("(?!");
    reveal_strlit("(?");
    assert(!pattern.contains('?') && !pattern.contains('\\') && !pattern.contains('*')
        && !pattern.contains('}') && !pattern.contains('|'));
    lemma_held_char(pattern, "(?<="@, 1);
    lemma_held_char(pattern, "(?<!"@, 1);
    lemma_held_char(pattern, "\\b"@, 0);
    lemma_held_char(pattern, "\\B"@, 0);
    lemma_held_char(pattern, "\\A"@, 0);
    lemma_held_char(pattern, "\\G"@, 0);
    lemma_held_char(pattern, "\\K"@, 0);
    lemma_held_char(pattern, "*?"@, 0);
    lemma_held_char(pattern, "??"@, 0);
    lemma_held_char(pattern, "}?"@, 0);
    lemma_held_char(pattern, "(?!$"@, 1);
    lemma_held_char(pattern, "(|"@, 1);
    lemma_held_char(pattern, "(?:|"@, 1);
    lemma_held_char(pattern, "||"@, 0);
    lemma_held_char(pattern, "|"@, 0);
    lemma_held_char(pattern, "(?"@, 1);
    assert(!super::super::calls::texts::read_anew(pattern));
    assert(!super::super::calls::lists::beyond_ascii_case(pattern, "abc"@));
}

/// What `\2` puts where `(b)` matches in abc: a\2c.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_b_rewritten()
    ensures
        super::super::calls::texts::taken(
            seq![
                opentide_semantics::text::Match {
                    start: 1,
                    end: 2,
                    groups: seq![Some(seq!['b']), Some(seq!['b'])],
                    names: Seq::empty(),
                },
            ],
            3,
        ) == seq![
            opentide_semantics::text::Match {
                start: 1,
                end: 2,
                groups: seq![Some(seq!['b']), Some(seq!['b'])],
                names: Seq::empty(),
            },
        ],
        super::super::calls::texts::rewritten(
            "abc"@,
            seq![
                opentide_semantics::text::Match {
                    start: 1,
                    end: 2,
                    groups: seq![Some(seq!['b']), Some(seq!['b'])],
                    names: Seq::empty(),
                },
            ],
            seq!['\\', '2'],
            0,
        ) == seq!['a', '\\', '2', 'c'],
{
    reveal_strlit("abc");
    let m = opentide_semantics::text::Match {
        start: 1,
        end: 2,
        groups: seq![Some(seq!['b']), Some(seq!['b'])],
        names: Seq::empty(),
    };
    let found = seq![m];
    assert(super::super::calls::texts::taken(found, 3) == found);
    let new = seq!['\\', '2'];
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(new.skip(1) =~= seq!['2']);
    assert(seq!['2'].skip(1) =~= Seq::<char>::empty());
    assert(new.subrange(1, 2) =~= seq!['2']);
    assert(seq!['2'].drop_last() =~= Seq::<char>::empty());
    assert(new.take(2) =~= new);
    assert(new.skip(2) =~= Seq::<char>::empty());
    reveal_with_fuel(super::super::calls::texts::put, 2);
    assert(super::super::calls::texts::put(new, m) =~= new);
    reveal_with_fuel(super::super::calls::texts::rewritten, 2);
    assert(found.skip(1) =~= Seq::<opentide_semantics::text::Match>::empty());
    assert("abc"@.subrange(0, 1) =~= seq!['a']);
    assert("abc"@.skip(2) =~= seq!['c']);
    assert(super::super::calls::texts::rewritten("abc"@, found, new, 0) =~= seq![
        'a',
        '\\',
        '2',
        'c',
    ]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_given_replace_with_a_missing_group(on: On, e: Expr, s: Expr, p: Expr, r: Expr)
    requires
        calls3(e, "replace"@, s, p, r),
        writes(s, "abc"@),
        writes(p, "(b)"@),
        writes(r, seq!['\\', '2']),
        opentide_semantics::text::regex_matches(
            opentide_semantics::words::Dialect::Pcre,
            "(b)"@,
            Seq::empty(),
            opentide_semantics::words::Case::Exact,
            opentide_semantics::text::Asks::Groups,
            "abc"@,
        ) == Some(
            seq![
                opentide_semantics::text::Match {
                    start: 1,
                    end: 2,
                    groups: seq![Some(seq!['b']), Some(seq!['b'])],
                    names: Seq::empty(),
                },
            ],
        ),
        made(on, s) == (Made { v: Value::Str("abc"@), ty: Ty::Str }),
        made(on, p) == (Made { v: Value::Str("(b)"@), ty: Ty::Str }),
        made(on, r) == (Made { v: Value::Str(seq!['\\', '2']), ty: Ty::Str }),
    ensures
        (super::super::calls::given(
            on,
            "replace"@,
            seq![made(on, s), made(on, p), made(on, r)],
            seq![s, p, r],
        ) == Some(Made { v: Value::Str(seq!['a', '\\', '2', 'c']), ty: Ty::Str })),
{
    hide(super::super::calls::texts::read_anew);
    hide(super::super::calls::lists::beyond_ascii_case);
    hide(super::super::calls::texts::rewritten);
    hide(super::super::calls::texts::taken);
    hide(made);
    hide(settled);
    hide(super::super::calls::texts::length_of);
    hide(super::super::calls::texts::cased);
    hide(super::super::calls::texts::trimmed);
    hide(super::super::calls::texts::substring);
    hide(super::super::calls::texts::url_decoded);
    hide(super::super::calls::texts::digest);
    hide(super::super::calls::texts::as_string);
    reveal_strlit("abc");
    reveal_strlit("(b)");
    lemma_replace();
    lemma_dispatch(on, "replace"@, seq![made(on, s), made(on, p), made(on, r)], seq![s, p, r]);
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("substr");
    reveal_strlit("replace");
    lemma_b_is_read();
    lemma_b_rewritten();

}

// ---- replace
/// Fault 9 of #5244: `replace("abc","(b)","\2")` is a\2c: a group the pattern lacks
/// stays as written (Splunk: a\2c). It is not ac, which an empty group would give.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn replace_with_a_missing_group(on: On, e: Expr, s: Expr, p: Expr, r: Expr)
    requires
        calls3(e, "replace"@, s, p, r),
        writes(s, "abc"@),
        writes(p, "(b)"@),
        writes(r, seq!['\\', '2']),
        opentide_semantics::text::regex_matches(
            opentide_semantics::words::Dialect::Pcre,
            "(b)"@,
            Seq::empty(),
            opentide_semantics::words::Case::Exact,
            opentide_semantics::text::Asks::Groups,
            "abc"@,
        ) == Some(
            seq![
                opentide_semantics::text::Match {
                    start: 1,
                    end: 2,
                    groups: seq![Some(seq!['b']), Some(seq!['b'])],
                    names: Seq::empty(),
                },
            ],
        ),
    ensures
        value(on, e) == Value::Str(seq!['a', '\\', '2', 'c']),
        value(on, e) != Value::Str(seq!['a', 'c']),
{
    hide(made);
    hide(settled);
    reveal_strlit("abc");
    reveal_strlit("(b)");
    lemma_text(on, s, "abc"@);
    lemma_text(on, p, "(b)"@);
    lemma_text(on, r, seq!['\\', '2']);
    lemma_replace();
    lemma_call3(on, e, "replace"@, s, p, r);
    lemma_given_replace_with_a_missing_group(on, e, s, p, r);
    lemma_settled(on.cols, e, Made { v: Value::Str(seq!['a', '\\', '2', 'c']), ty: Ty::Str });
}

// ---- IN and in()
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_among(on: On, e: Expr, x: Expr, b: Expr)
    requires
        e.says matches Says::Among(a, is) && *a == x && is@ == seq![b],
    ensures
        made(on, e) == (Made {
            v: super::operators::among(made(on, x), seq![made(on, b)]),
            ty: Ty::Bool,
        }),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::operators::compared);
    hide(super::operators::chained);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::known);
    hide(super::typing::checked);
    hide(settled);
    hide(call_made);
    hide(super::call_of);
    hide(super::operators::among);
    assert(super::parts_made(on, e) =~= seq![made(on, b)]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_given_a_list_in_numbers(on: On, e: Expr, f: Expr, m: Expr, one: Expr)
    requires
        e.says matches Says::Among(a, is) && *a == m && is@ == seq![one],
        calls2(f, "in"@, m, one),
        names(m, "m"@),
        numbers(one, "1"@),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        (super::super::calls::given(on, "in"@, seq![made(on, m), made(on, one)], seq![m, one])
            == Some(super::super::calls::conditions::outcome(false))),
{
    hide(made);
    hide(settled);
    hide(super::super::calls::conditions::is_number);
    hide(super::super::calls::conditions::is_string);
    hide(super::super::calls::conditions::is_whole);
    hide(super::super::calls::conditions::matched);
    hide(super::super::calls::conditions::in_net);
    hide(super::super::calls::conditions::like_holds);
    lemma_one();
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_in();
    lemma_dispatch(on, "in"@, seq![made(on, m), made(on, one)], seq![m, one]);
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("isint");
    reveal_strlit("match");
    reveal_strlit("like");
    reveal_strlit("cidrmatch");
    reveal_strlit("in");
    let args = seq![made(on, m), made(on, one)];
    assert(args.skip(1) =~= seq![made(on, one)]);
    assert(super::super::calls::conditions::is_value(made(on, m), made(on, one)) == Some(false));

}

/// Open point 2 of #5728: `m IN (1)` with m of 1, 2, 3 is false, as `in(m,1)` is: a
/// list is never a number that is written (Splunk: false for both, where as texts
/// both would be true).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_list_in_numbers(on: On, e: Expr, f: Expr, m: Expr, one: Expr)
    requires
        e.says matches Says::Among(a, is) && *a == m && is@ == seq![one],
        calls2(f, "in"@, m, one),
        names(m, "m"@),
        numbers(one, "1"@),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        value(on, e) == Value::Bool(false),
        value(on, f) == Value::Bool(false),
{
    hide(made);
    hide(settled);
    lemma_one();
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_among(on, e, m, one);
    let all = seq![made(on, one)];
    assert(super::operators::compared(Sign::Eq, made(on, m), all[0]) == Value::Missing);
    lemma_in();
    lemma_call2(on, f, "in"@, m, one);
    lemma_given_a_list_in_numbers(on, e, f, m, one);
    lemma_settled(on.cols, f, super::super::calls::conditions::outcome(false));
}

/// A text is itself as the text of a value of a list.
proof fn lemma_element_is_its_text(of: Text)
    ensures
        super::operators::element_text(Value::Str(of)) == Some(of),
{
}

/// None of 1, 2 and 3 as texts is 01.
proof fn lemma_no_zero_one()
    ensures
        !super::operators::has_text(one_two_three(), Some("01"@)),
{
    hide(super::operators::element_text);
    reveal_strlit("01");
    reveal_strlit("1");
    reveal_strlit("2");
    reveal_strlit("3");
    lemma_element_is_its_text("1"@);
    lemma_element_is_its_text("2"@);
    lemma_element_is_its_text("3"@);
    let items = one_two_three();
    assert(items[0] == Value::Str("1"@));
    assert(items[1] == Value::Str("2"@));
    assert(items[2] == Value::Str("3"@));
    assert("01"@.len() == 2 && "1"@.len() == 1 && "2"@.len() == 1 && "3"@.len() == 1);
}

/// Fault 5 of #5244: `o=m` with o 01 and m of 1, 2, 3 is false: a field and a list
/// compare as texts (Splunk: false), where as numbers 01 is 1.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_field_equal_to_a_list(on: On, e: Expr, o: Expr, m: Expr)
    requires
        compares(e, Sign::Eq, o, m),
        names(o, "o"@),
        names(m, "m"@),
        holding(on, "o"@, Value::Str("01"@)),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        value(on, e) == Value::Bool(false),
{
    hide(made);
    hide(settled);
    hide(super::operators::has_text);
    lemma_name(on, o, "o"@, Value::Str("01"@));
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_compared(on, e, Sign::Eq, o, m);
    lemma_no_zero_one();
}

/// `m=1` with m of 1, 2, 3 is undecided, and `m="1"` true (Splunk: undecided and true).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_list_equal_to_a_number(on: On, e: Expr, f: Expr, m: Expr, one: Expr, t: Expr)
    requires
        compares(e, Sign::Eq, m, one),
        compares(f, Sign::Eq, m, t),
        names(m, "m"@),
        numbers(one, "1"@),
        writes(t, "1"@),
        holding(on, "m"@, Value::List(one_two_three())),
    ensures
        value(on, e) == Value::Missing,
        value(on, f) == Value::Bool(true),
{
    hide(made);
    hide(settled);
    reveal_strlit("1");
    lemma_one();
    lemma_name(on, m, "m"@, Value::List(one_two_three()));
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_text(on, t, "1"@);
    lemma_compared(on, e, Sign::Eq, m, one);
    lemma_compared(on, f, Sign::Eq, m, t);
    assert(super::operators::element_text(one_two_three()[0]) == Some("1"@));
}

// ---- The order of a chain
/// `2+3*4` is 14: `*` first (Splunk: 14).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn times_before_plus(on: On, e: Expr, two: Expr, three: Expr, four: Expr)
    requires
        joins2(e, two, Join::Plus, three, Join::Times, four),
        numbers(two, "2"@),
        numbers(three, "3"@),
        numbers(four, "4"@),
    ensures
        value(on, e) == Value::Int(14),
        value(on, e) != Value::Int(20),
{
    hide(made);
    hide(settled);
    reveal_strlit("2");
    reveal_strlit("3");
    reveal_strlit("4");
    assert("2"@ =~= seq!['2']);
    assert("3"@ =~= seq!['3']);
    assert("4"@ =~= seq!['4']);
    lemma_digit('2');
    lemma_digit('3');
    lemma_digit('4');
    lemma_number(on, two, "2"@, Value::Int(2));
    lemma_number(on, three, "3"@, Value::Int(3));
    lemma_number(on, four, "4"@, Value::Int(4));
    lemma_joined2_tight(on, e, two, Join::Plus, three, Join::Times, four);
    lemma_settled(on.cols, e, Made { v: Value::Int(14), ty: Ty::Num });
}

/// `1+2 . 3` is 33: `+` and `.` from the left (Splunk: 33).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn plus_then_point(on: On, e: Expr, one: Expr, two: Expr, three: Expr)
    requires
        joins2(e, one, Join::Plus, two, Join::Point, three),
        numbers(one, "1"@),
        numbers(two, "2"@),
        numbers(three, "3"@),
    ensures
        value(on, e) == Value::Str("33"@),
{
    hide(made);
    hide(settled);
    reveal_strlit("2");
    reveal_strlit("3");
    reveal_strlit("33");
    assert("2"@ =~= seq!['2']);
    assert("3"@ =~= seq!['3']);
    lemma_digit('2');
    lemma_digit('3');
    lemma_one();
    lemma_number(on, one, "1"@, Value::Int(1));
    lemma_number(on, two, "2"@, Value::Int(2));
    lemma_number(on, three, "3"@, Value::Int(3));
    lemma_joined2(on, e, one, Join::Plus, two, Join::Point, three);
    lemma_int_text(3);
    assert(opentide_semantics::text::digit(3) == '3');
    assert(seq!['3'] + seq!['3'] =~= "33"@);
    lemma_settled(on.cols, e, Made { v: Value::Str("33"@), ty: Ty::Str });
}

// ---- The review of #5728 (review 1, F1 and F2)
/// `(k * d) / d` is `k`.
proof fn lemma_whole_part(k: int, d: int)
    requires
        d > 0,
    ensures
        opentide_semantics::number::down(k * d, d) == k,
{
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k, d);
    assert(k * d == d * k) by (nonlinear_arith);
}

/// R1 of the review (and F1 before it): `round(0.44999999999999996,1)` is 0.5 in
/// Splunk, which computes in doubles. The product by 10 is the double 4.5 and 4.5 + 0.5
/// is 5, though the exact `x` is below 0.45, so that rounding `x` exactly gives 0.4. The
/// IEEE steps are taken as given, as Splunk's `printf("%.17g")` shows them: `x` is a
/// double (its own nearest), the product by 10 is exactly 4.5, and the sum exactly 5.
proof fn round_by_the_doubles_up(x: Value, n: int, d: int, n1: int, d1: int, n2: int, d2: int)
    requires
        x is Real,
        opentide_semantics::number::fraction(x) == (n, d),
        super::super::calls::numbers::double_of(n, d) == Some((n, d)),
        super::super::calls::numbers::double_of(n * 10, d) == Some((n1, d1)),
        2 * n1 == 9 * d1,
        super::super::calls::numbers::double_of(2 * n1 + d1, 2 * d1) == Some((n2, d2)),
        n2 == 5 * d2,
        d2 > 0,
    ensures
        super::super::calls::numbers::rounded_count(x, 1) == Some(5int),
        super::super::calls::numbers::rounded_count(x, 1) != Some(4int),
{
    hide(super::super::calls::numbers::double_of);
    assert(opentide_semantics::number::ten_to(1) == 10) by {
        reveal_with_fuel(opentide_semantics::number::ten_to, 2);
    }
    lemma_whole_part(5, d2);
}

/// R1 of the review: `round(0.49999999999999994)` is 1 in Splunk: 0.49999999999999994
/// + 0.5 is the double 1, where the exact sum is below 1, so rounding exactly gives 0.
proof fn round_by_the_doubles_to_one(x: Value, n: int, d: int, n2: int, d2: int)
    requires
        x is Real,
        opentide_semantics::number::fraction(x) == (n, d),
        super::super::calls::numbers::double_of(n, d) == Some((n, d)),
        super::super::calls::numbers::double_of(2 * n + d, 2 * d) == Some((n2, d2)),
        n2 == d2,
        d2 > 0,
    ensures
        super::super::calls::numbers::rounded_count(x, 0) == Some(1int),
        super::super::calls::numbers::rounded_to(Made { v: x, ty: Ty::Num }, 0) == Some(
            Made { v: Value::Int(1), ty: Ty::Num },
        ),
        super::super::calls::numbers::rounded_to(Made { v: x, ty: Ty::Num }, 0) != Some(
            Made { v: Value::Int(0), ty: Ty::Num },
        ),
{
    hide(super::super::calls::numbers::double_of);
    assert(opentide_semantics::number::ten_to(0) == 1) by {
        reveal_with_fuel(opentide_semantics::number::ten_to, 1);
    }
    assert(n * 1 == n);
    lemma_whole_part(1, d2);
}

/// R1 of the review: `round(4503599627370497)` is 4503599627370498 in Splunk: the whole
/// number is a double, and it plus 0.5 lies halfway between two doubles, so it goes to
/// the even one. The two steps are taken as given.
proof fn round_by_the_doubles_to_even(n2: int, d2: int)
    requires
        super::super::calls::numbers::double_of(4503599627370497int, 1int) == Some(
            (4503599627370497int, 1int),
        ),
        super::super::calls::numbers::double_of(9007199254740995int, 2int) == Some((n2, d2)),
        n2 == 4503599627370498 * d2,
        d2 > 0,
    ensures
        super::super::calls::numbers::rounded_to(
            Made { v: Value::Int(4503599627370497), ty: Ty::Num },
            0,
        ) == Some(Made { v: Value::Int(4503599627370498), ty: Ty::Num }),
{
    hide(super::super::calls::numbers::double_of);
    assert(opentide_semantics::number::ten_to(0) == 1) by {
        reveal_with_fuel(opentide_semantics::number::ten_to, 1);
    }
    lemma_whole_part(4503599627370498, d2);
}

/// F1 of the review: `round(1.005,2)` is 1.00 in Splunk, not 1.01: the product by 100
/// is the double 100.49999999999999, and that plus 0.5 is below 101.
proof fn round_by_the_doubles_down(x: Value, n: int, d: int, n1: int, d1: int, n2: int, d2: int)
    requires
        x is Real,
        opentide_semantics::number::fraction(x) == (n, d),
        super::super::calls::numbers::double_of(n, d) == Some((n, d)),
        super::super::calls::numbers::double_of(n * 100, d) == Some((n1, d1)),
        super::super::calls::numbers::double_of(2 * n1 + d1, 2 * d1) == Some((n2, d2)),
        100 * d2 <= n2 < 101 * d2,
        d2 > 0,
    ensures
        super::super::calls::numbers::rounded_count(x, 2) == Some(100int),
        super::super::calls::numbers::rounded_count(x, 2) != Some(101int),
{
    hide(super::super::calls::numbers::double_of);
    assert(opentide_semantics::number::ten_to(2) == 100) by {
        reveal_with_fuel(opentide_semantics::number::ten_to, 3);
    }
    assert(n2 / d2 == 100) by (nonlinear_arith)
        requires
            100 * d2 <= n2 < 101 * d2,
            d2 > 0,
    ;
}

/// What a box of `round` is: fewer than no digits, or more than 22.
proof fn round_past_its_places(x: Made)
    ensures
        super::super::calls::numbers::rounded_to(x, -1) is None,
        super::super::calls::numbers::rounded_to(x, 23) is None,
{
}

/// `round` of two is `rounded_to`, where the place is written.
proof fn lemma_round_two(args: Seq<Made>, written: Seq<Expr>)
    requires
        args.len() == 2,
        written.len() == 2,
        numbers(written[1], "1"@),
    ensures
        super::super::calls::numbers::given("round"@, args, written)
            == super::super::calls::numbers::rounded_to(args[0], 1),
{
    hide(super::super::calls::numbers::rounded_to);
    hide(super::super::calls::numbers::to_number);
    hide(super::super::calls::numbers::kept);
    hide(super::super::calls::numbers::of_doubles);
    hide(super::super::calls::numbers::extreme_of);
    hide(super::super::calls::numbers::bitwise);
    reveal_strlit("tonumber");
    reveal_strlit("round");
    lemma_one();
}

/// " 7 " without the spaces at its ends is 7.
proof fn lemma_unspaced_seven()
    ensures
        super::super::calls::numbers::unspaced(seq![' ', '7', ' ']) == Some(seq!['7']),
        super::super::calls::numbers::has_blank(seq![' ', '7', ' ']),
{
    let s = seq![' ', '7', ' '];
    let is_space = |c: char| c == ' ';
    reveal_with_fuel(opentide_semantics::function::trimmed_start, 3);
    reveal_with_fuel(opentide_semantics::function::trimmed_end, 3);
    assert(s.skip(1) =~= seq!['7', ' ']);
    let a = opentide_semantics::function::trimmed_start(s, is_space);
    assert(a =~= seq!['7', ' ']);
    assert(a.drop_last() =~= seq!['7']);
    let t = opentide_semantics::function::trimmed_end(a, is_space);
    assert(t =~= seq!['7']);
    assert(super::super::calls::numbers::blank(s[0]));
    assert(!super::super::calls::numbers::has_blank(t));
}

/// A bit function reads a field of " 7 " as 7.
proof fn lemma_bit_seven()
    ensures
        super::super::calls::numbers::bit_operand(
            Made { v: Value::Str(seq![' ', '7', ' ']), ty: Ty::Field },
        ) == Some(Some(7i64)),
{
    hide(super::super::calls::numbers::unspaced);
    hide(super::super::calls::numbers::has_blank);
    lemma_unspaced_seven();
    lemma_digit('7');
    let m = Made { v: Value::Str(seq![' ', '7', ' ']), ty: Ty::Field };
    assert(super::super::plain(m.v) == m.v);
    assert(opentide_semantics::value::one(m.v) == m.v);
    assert(super::super::calls::numbers::bit_number(m) == Some(read_number(seq!['7'])));
    assert(super::super::calls::numbers::bit_number(m) == Some(Some(Value::Int(7))));
    assert(opentide_semantics::number::number(Value::Int(7)) == Some(Value::Int(7)));
    assert(opentide_semantics::number::fraction(Value::Int(7)) == (7int, 1int));
    assert(opentide_semantics::number::whole(Value::Int(7)) == Some(7int));
}

/// A bit function reads the number 3 as 3.
proof fn lemma_bit_three()
    ensures
        super::super::calls::numbers::bit_operand(Made { v: Value::Int(3), ty: Ty::Num }) == Some(
            Some(3i64),
        ),
{
}

/// F2 of the review: a field of " 7 " is 7 to a bit function (Splunk: `bit_and(n,3)` is
/// 3), though no other function reads it as a number.
proof fn bits_of_a_field_with_spaces()
    ensures
        super::super::calls::numbers::bitwise(
            Made { v: Value::Str(seq![' ', '7', ' ']), ty: Ty::Field },
            Made { v: Value::Int(3), ty: Ty::Num },
            |x: i64, y: i64| x & y,
        ) == Some(Made { v: Value::Int(3), ty: Ty::Num }),
        super::as_number(Made { v: Value::Str(seq![' ', '7', ' ']), ty: Ty::Field }) is None,
{
    hide(super::super::calls::numbers::bit_operand);
    lemma_bit_seven();
    lemma_bit_three();
    assert((7i64 & 3i64) == 3i64) by (bit_vector);
    lemma_no_number(seq![' ', '7', ' ']);
}

/// A field with a tab at its end is a box to a bit function: Splunk was asked of
/// spaces only.
proof fn bits_of_a_field_with_a_tab()
    ensures
        super::super::calls::numbers::bitwise(
            Made { v: Value::Str(seq!['7', '\t']), ty: Ty::Field },
            Made { v: Value::Int(3), ty: Ty::Num },
            |x: i64, y: i64| x & y,
        ) is None,
{
    let s = seq!['7', '\t'];
    let is_space = |c: char| c == ' ';
    reveal_with_fuel(opentide_semantics::function::trimmed_start, 2);
    reveal_with_fuel(opentide_semantics::function::trimmed_end, 2);
    let a = opentide_semantics::function::trimmed_start(s, is_space);
    assert(a == s);
    let t = opentide_semantics::function::trimmed_end(a, is_space);
    assert(t == s);
    assert(super::super::calls::numbers::blank(s[1]));
    assert(super::super::calls::numbers::has_blank(s));
    assert(super::super::plain(Value::Str(s)) == Value::Str(s));
}

// ---- Names with points
/// The parts of `n.2.5`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_points()
    ensures
        opentide_semantics::text::split("n.2.5"@, "."@) == seq!["n"@, "2"@, "5"@],
        opentide_semantics::text::joined(seq!["2"@, "5"@], "."@) == "2.5"@,
{
    use opentide_semantics::text::{find, split, joined, starts};
    reveal_strlit("n.2.5");
    reveal_strlit(".");
    reveal_strlit("n");
    reveal_strlit("2");
    reveal_strlit("5");
    reveal_strlit("2.5");
    let s = "n.2.5"@;
    let d = "."@;
    assert(d =~= seq!['.']);
    assert(s.skip(0).take(1)[0] == 'n');
    assert(!starts(s.skip(0), d));
    assert(s.skip(1).take(1) =~= d);
    assert(find(s, d, 1) == Some(1nat));
    assert(find(s, d, 0) == Some(1nat));
    let r = s.skip(2);
    assert(r =~= "2.5"@);
    assert(s.take(1) =~= "n"@);
    assert(r.skip(0).take(1)[0] == '2');
    assert(!starts(r.skip(0), d));
    assert(r.skip(1).take(1) =~= d);
    assert(find(r, d, 1) == Some(1nat));
    assert(find(r, d, 0) == Some(1nat));
    let t = r.skip(2);
    assert(t =~= "5"@);
    assert(r.take(1) =~= "2"@);
    assert(t.skip(0).take(1)[0] == '5');
    assert(!starts(t.skip(0), d));
    assert(!starts(t.skip(1), d));
    assert(find(t, d, 2) is None);
    assert(find(t, d, 1) is None);
    assert(find(t, d, 0) is None);
    assert(split(t, d) == seq![t]);
    assert(split(r, d) =~= seq![r.take(1)] + split(t, d));
    assert(split(s, d) =~= seq![s.take(1)] + split(r, d));
    assert(split(s, d) =~= seq!["n"@, "2"@, "5"@]);
    let parts = seq!["2"@, "5"@];
    assert(parts.drop_last() =~= seq!["2"@]);
    assert(joined(parts, d) == joined(seq!["2"@], d) + d + "5"@);
    assert("2"@ + d + "5"@ =~= "2.5"@);
}

/// A name with points is what [`super::name_made`] makes of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_name_with_points(on: On, e: Expr, name: Text)
    requires
        e.says matches Says::Name(n) && n@ == name,
    ensures
        made(on, e) == super::name_made(on, name),
{
    hide(super::name_made);
    hide(super::call_of);
    hide(settled);
    hide(super::operators::chained);
    hide(super::parts_made);
}

/// `5` and then a number of a double that writes itself as 2.5: 52.5.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_five_then_half(on: On, half: Value)
    requires
        half is Real,
        opentide_semantics::json::as_text(half) == Some("2.5"@),
        read_number("2.5"@) == Some(half),
        holding(on, "n"@, Value::Str("5"@)),
    ensures
        super::pointed(on, Made { v: Value::Str("5"@), ty: Ty::Field }, seq!["2"@, "5"@]) == (Made {
            v: Value::Str("52.5"@),
            ty: Ty::Str,
        }),
{
    hide(read_number);
    reveal_strlit("5");
    reveal_strlit("52.5");
    reveal_strlit("2.5");
    lemma_points();
    assert("5"@ + "2.5"@ =~= "52.5"@);
}

/// Fault 1 of #5244: `n.2.5` with n 5 is n and then 2.5, 52.5, not n, 2 and 5
/// (Splunk: 52.5). The double that 2.5 reads as is taken as given, with its text.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn a_name_with_a_number_after_points(on: On, e: Expr, half: Value)
    requires
        e.says matches Says::Name(n) && n@ == "n.2.5"@,
        holding(on, "n"@, Value::Str("5"@)),
        half is Real,
        read_number("2.5"@) == Some(half),
        opentide_semantics::json::as_text(half) == Some("2.5"@),
    ensures
        value(on, e) == Value::Str("52.5"@),
        value(on, e) != Value::Str("525"@),
{
    hide(made);
    hide(super::pointed);
    hide(read_number);
    reveal_strlit("n.2.5");
    reveal_strlit("52.5");
    reveal_strlit("525");
    reveal_strlit("n");
    lemma_name_with_points(on, e, "n.2.5"@);
    lemma_points();
    assert("n.2.5"@.contains('.')) by {
        assert("n.2.5"@[1] == '.');
    }
    let parts = seq!["n"@, "2"@, "5"@];
    assert(parts.skip(1) =~= seq!["2"@, "5"@]);
    assert(super::field(on, parts[0]) == Value::Str("5"@));
    lemma_five_then_half(on, half);
}

/// `l` inside two `mvmap`s is the whole field again.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_l_inside_two_mvmaps(on: On, l: Expr, x: Value, y: Value)
    requires
        names(l, "l"@),
        holding(on, "l"@, Value::List(b_a_b())),
        !(x is List),
        on.cols.elements == Map::<Text, Text>::empty(),
    ensures
        made(super::inside(super::inside(on, "l"@, x), "m"@, y), l) == (Made {
            v: Value::List(b_a_b()),
            ty: Ty::Field,
        }),
{
    hide(settled);
    reveal_strlit("l");
    reveal_strlit("m");
    let inner = super::inside(super::inside(on, "l"@, x), "m"@, y);
    assert(inner.cols.elements.dom() =~= set!["m"@]);
    assert(!inner.cols.elements.contains_key("l"@));
    assert(place_of(inner.cols, "l"@) == place_of(on.cols, "l"@));
    assert(read(inner, place_of(inner.cols, "l"@)) == Value::List(b_a_b()));
    lemma_name(inner, l, "l"@, Value::List(b_a_b()));
}

/// `mvcount` is the list calls' `count`.
#[verifier::spinoff_prover]
proof fn lemma_given_mvcount(m: Made, l: Expr)
    ensures
        super::super::calls::lists::given("mvcount"@, seq![m], seq![l]) == Some(
            super::super::calls::lists::count(m),
        ),
{
    hide(super::super::calls::lists::count);
    reveal_strlit("mvindex");
    reveal_strlit("mvcount");
}

/// `mvcount` of a list of three is 3.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvcount_of_the_list(on: On, l: Expr)
    requires
        made(on, l) == (Made { v: Value::List(b_a_b()), ty: Ty::Field }),
    ensures
        super::call_made(on, "mvcount"@, seq![made(on, l)], seq![l]) == (Made {
            v: Value::Int(3),
            ty: Ty::Num,
        }),
{
    hide(made);
    hide(settled);
    hide(super::super::calls::lists::given);
    lemma_mvcount();
    lemma_dispatch(on, "mvcount"@, seq![made(on, l)], seq![l]);
    lemma_given_mvcount(made(on, l), l);
}

/// Fault 10 of #5244: in `mvmap(l, mvmap(m, mvcount(l)))` the inner `mvmap` has an
/// element of its own, so `l` there is the whole field again: `mvcount(l)` is 3 for
/// each value (Splunk: nine values of 3), not 1.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn an_outer_list_inside_a_nested_mvmap(on: On, e: Expr, l: Expr, x: Value, y: Value)
    requires
        calls1(e, "mvcount"@, l),
        names(l, "l"@),
        holding(on, "l"@, Value::List(b_a_b())),
        !(x is List),
        on.cols.elements == Map::<Text, Text>::empty(),
    ensures
        value(super::inside(super::inside(on, "l"@, x), "m"@, y), e) == Value::Int(3),
        value(super::inside(super::inside(on, "l"@, x), "m"@, y), e) != Value::Int(1),
{
    hide(made);
    hide(settled);
    lemma_l_inside_two_mvmaps(on, l, x, y);
    let inner = super::inside(super::inside(on, "l"@, x), "m"@, y);
    lemma_mvcount_of_the_list(inner, l);
    lemma_call1(inner, e, "mvcount"@, l);
    lemma_settled(inner.cols, e, Made { v: Value::Int(3), ty: Ty::Num });
}

/// Where `isnum` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_isnum()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("isnum"@, args) is None,
        !super::super::calls::texts::is_one("isnum"@),
        !super::super::calls::lists::is_one("isnum"@),
        super::super::calls::conditions::is_one("isnum"@),
        !super::super::calls::numbers::is_one("isnum"@),
        !super::super::calls::times::is_one("isnum"@),
        "isnum"@ != "mvfilter"@,
        "isnum"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `mvindex` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvindex()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("mvindex"@, args) is None,
        !super::super::calls::texts::is_one("mvindex"@),
        super::super::calls::lists::is_one("mvindex"@),
        !super::super::calls::conditions::is_one("mvindex"@),
        !super::super::calls::numbers::is_one("mvindex"@),
        !super::super::calls::times::is_one("mvindex"@),
        "mvindex"@ != "mvfilter"@,
        "mvindex"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `bit_and` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_bit_and()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("bit_and"@, args) is None,
        !super::super::calls::texts::is_one("bit_and"@),
        !super::super::calls::lists::is_one("bit_and"@),
        !super::super::calls::conditions::is_one("bit_and"@),
        super::super::calls::numbers::is_one("bit_and"@),
        !super::super::calls::times::is_one("bit_and"@),
        "bit_and"@ != "mvfilter"@,
        "bit_and"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `min` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_min()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("min"@, args) is None,
        !super::super::calls::texts::is_one("min"@),
        !super::super::calls::lists::is_one("min"@),
        !super::super::calls::conditions::is_one("min"@),
        super::super::calls::numbers::is_one("min"@),
        !super::super::calls::times::is_one("min"@),
        "min"@ != "mvfilter"@,
        "min"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `max` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_max()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("max"@, args) is None,
        !super::super::calls::texts::is_one("max"@),
        !super::super::calls::lists::is_one("max"@),
        !super::super::calls::conditions::is_one("max"@),
        super::super::calls::numbers::is_one("max"@),
        !super::super::calls::times::is_one("max"@),
        "max"@ != "mvfilter"@,
        "max"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `replace` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_replace()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("replace"@, args) is None,
        super::super::calls::texts::is_one("replace"@),
        !super::super::calls::lists::is_one("replace"@),
        !super::super::calls::conditions::is_one("replace"@),
        !super::super::calls::numbers::is_one("replace"@),
        !super::super::calls::times::is_one("replace"@),
        "replace"@ != "mvfilter"@,
        "replace"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `mvappend` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvappend()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("mvappend"@, args) is None,
        !super::super::calls::texts::is_one("mvappend"@),
        super::super::calls::lists::is_one("mvappend"@),
        !super::super::calls::conditions::is_one("mvappend"@),
        !super::super::calls::numbers::is_one("mvappend"@),
        !super::super::calls::times::is_one("mvappend"@),
        "mvappend"@ != "mvfilter"@,
        "mvappend"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `in` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_in()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("in"@, args) is None,
        !super::super::calls::texts::is_one("in"@),
        !super::super::calls::lists::is_one("in"@),
        super::super::calls::conditions::is_one("in"@),
        !super::super::calls::numbers::is_one("in"@),
        !super::super::calls::times::is_one("in"@),
        "in"@ != "mvfilter"@,
        "in"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `like` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_like()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("like"@, args) is None,
        !super::super::calls::texts::is_one("like"@),
        !super::super::calls::lists::is_one("like"@),
        super::super::calls::conditions::is_one("like"@),
        !super::super::calls::numbers::is_one("like"@),
        !super::super::calls::times::is_one("like"@),
        "like"@ != "mvfilter"@,
        "like"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `mvcount` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvcount()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("mvcount"@, args) is None,
        !super::super::calls::texts::is_one("mvcount"@),
        super::super::calls::lists::is_one("mvcount"@),
        !super::super::calls::conditions::is_one("mvcount"@),
        !super::super::calls::numbers::is_one("mvcount"@),
        !super::super::calls::times::is_one("mvcount"@),
        "mvcount"@ != "mvfilter"@,
        "mvcount"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `mvjoin` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_mvjoin()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("mvjoin"@, args) is None,
        !super::super::calls::texts::is_one("mvjoin"@),
        super::super::calls::lists::is_one("mvjoin"@),
        !super::super::calls::conditions::is_one("mvjoin"@),
        !super::super::calls::numbers::is_one("mvjoin"@),
        !super::super::calls::times::is_one("mvjoin"@),
        "mvjoin"@ != "mvfilter"@,
        "mvjoin"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `tostring` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_tostring()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("tostring"@, args) is None,
        super::super::calls::texts::is_one("tostring"@),
        !super::super::calls::lists::is_one("tostring"@),
        !super::super::calls::conditions::is_one("tostring"@),
        !super::super::calls::numbers::is_one("tostring"@),
        !super::super::calls::times::is_one("tostring"@),
        "tostring"@ != "mvfilter"@,
        "tostring"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

/// Where `substr` is looked up.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_substr()
    ensures
        forall|args: Seq<Made>| #[trigger] super::chosen("substr"@, args) is None,
        super::super::calls::texts::is_one("substr"@),
        !super::super::calls::lists::is_one("substr"@),
        !super::super::calls::conditions::is_one("substr"@),
        !super::super::calls::numbers::is_one("substr"@),
        !super::super::calls::times::is_one("substr"@),
        "substr"@ != "mvfilter"@,
        "substr"@ != "mvmap"@,
{
    reveal_strlit("abs");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("atan2");
    reveal_strlit("bit_and");
    reveal_strlit("bit_or");
    reveal_strlit("bit_xor");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("ceiling");
    reveal_strlit("cidrmatch");
    reveal_strlit("coalesce");
    reveal_strlit("cos");
    reveal_strlit("false");
    reveal_strlit("floor");
    reveal_strlit("if");
    reveal_strlit("ifnull");
    reveal_strlit("in");
    reveal_strlit("isint");
    reveal_strlit("isnotnull");
    reveal_strlit("isnull");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("ln");
    reveal_strlit("log");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("match");
    reveal_strlit("max");
    reveal_strlit("md5");
    reveal_strlit("min");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfilter");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvmap");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("now");
    reveal_strlit("null");
    reveal_strlit("nullif");
    reveal_strlit("pi");
    reveal_strlit("relative_time");
    reveal_strlit("replace");
    reveal_strlit("round");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("sin");
    reveal_strlit("split");
    reveal_strlit("sqrt");
    reveal_strlit("strftime");
    reveal_strlit("substr");
    reveal_strlit("tan");
    reveal_strlit("tonumber");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("true");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
    reveal_strlit("validate");
}

} // verus!
