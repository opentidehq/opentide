//! An aggregate of a constant, `SUM(5)` or `MIN("a")`: Elasticsearch works it out of the
//! constant before it reads a row (`SubstituteSurrogateAggregations.java`), so that it gives the
//! same over no rows, but a `SUM`, which is the constant times the number of rows.
//!
//! Verus: proved in #5242
//!
//! The module counts the rows, as for `COUNT(*)`, and the column of the field is computed of that
//! count and the constant ([`shown_fixed`]). The constants are the numbers, the texts and the
//! booleans that the query writes out. Elasticsearch folds more, such as `SUM(1 + 1)`, and may
//! compute others row by row (`stages::moved_to_eval`): those wait.
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Call;
use opentide_esql::reading::{Expr, Says, Sign};
use opentide_mir::{Value as Read, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, is_finite};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};
use vstd::prelude::*;

use super::arithmetic::{negated_number, plain_step};
#[cfg(verus_keep_ghost)]
use super::arithmetic_proof::plain_worth;
use super::expr::constant;
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_minus_types, agrees_written_types, column_in, lemma_leading, number_says, refused,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Columns, as_double, number_literal_type, row_free, type_of, written_number};
#[cfg(verus_keep_ghost)]
use super::stages::aggregate_type;
#[cfg(verus_keep_ghost)]
use super::stats_made::{is_flag, says_flag};
use super::stats_made::{is_folded, percent_of};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{counts_rows, is_percent, is_precision, reads_one, shown};
use super::value::{Ty, Val, number};
use super::widened::widened;
#[cfg(verus_keep_ghost)]
use super::widened::widened_of;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{gives as term_gives, lemma_plain_gives, value_in, worth};

verus! {

/// -0.0, which no number without a sign is.
pub(super) spec const BELOW_ZERO: u64 = 0x8000_0000_0000_0000u64;

/// The value of a constant that the query writes out: a number, with a `-` or not, a text, a
/// boolean or null.
pub(super) open spec fn fixed_value(of: Expr) -> Option<Value> {
    match of.says {
        Says::Null => Some(Value::Missing),
        Says::Minus(x) => match x.says {
            Says::Number(s) => if refused(seq!['-'] + s@) {
                None
            } else {
                Some(written_number(s@, true))
            },
            _ => None,
        },
        Says::Bool(b) => Some(Value::Bool(b)),
        Says::Text(Some(s)) => Some(Value::Str(s@)),
        Says::Number(s) => if refused(s@) {
            None
        } else {
            Some(written_number(s@, false))
        },
        _ => None,
    }
}

/// It reads no row.
pub(super) proof fn lemma_fixed_free(of: Expr)
    requires
        fixed_value(of) is Some,
    ensures
        row_free(of),
{
    reveal_with_fuel(row_free, 2);
}

/// An aggregate that reads a column is none of these.
pub(super) proof fn lemma_reads_apart(c: Call)
    requires
        reads_one(c),
    ensures
        !counts_rows(c) && !fixes(c),
{
    if fixed_value(c.args@[0]) is Some {
        lemma_fixed_free(c.args@[0]);
    }
}

/// Its type is the same beside any columns.
pub(super) proof fn lemma_fixed_type(of: Expr, cols: Columns, beside: Columns)
    requires
        fixed_value(of) is Some,
    ensures
        type_of(cols, of) == type_of(beside, of),
{
    reveal_with_fuel(type_of, 2);
}

/// Whether an expression is such a constant, and not null.
pub(super) open spec fn is_there(of: Expr) -> bool {
    fixed_value(of) matches Some(v) && !(v is Missing)
}

/// Its type here is the one the lowering reads.
pub(super) open spec fn agrees_fixed(of: Expr) -> bool {
    &&& agrees_written_types(of) && agrees_minus_types(of)
    &&& of.says matches Says::Minus(x) ==> agrees_written_types(*x)
}

/// Whether a value is a number that a sum of it alone gives again.
pub(super) open spec fn is_sound(v: Value) -> bool {
    match v {
        Value::Int(n) => i64::MIN <= n <= i64::MAX,
        Value::Real(r) => is_finite(r) && r != BELOW_ZERO,
        _ => false,
    }
}

/// Whether an aggregate is one that is worked out of a constant. `COUNT` of one counts the rows,
/// but of null, which is 0.
pub(super) open spec fn fixes(c: Call) -> bool {
    &&& c.args@.len() > 0 && fixed_value(c.args@[0]) is Some && agrees_fixed(c.args@[0])
    &&& {
        let name = c.name@;
        let own = fixed_value(c.args@[0])->0;
        let number = is_sound(own) || own is Missing;
        ||| c.args@.len() == 1 && own is Missing && name == "count"@
        ||| c.args@.len() == 1 && (name == "min"@ || name == "max"@ || name == "count_distinct"@)
        ||| c.args@.len() == 1 && number && (name == "sum"@ || name == "avg"@ || name == "median"@)
        ||| c.args@.len() == 2 && name == "count_distinct"@ && is_precision(c.args@[1])
        ||| c.args@.len() == 2 && number && name == "percentile"@ && is_percent(c.args@[1])
        ||| c.args@.len() == 2 && number && name == "weighted_avg"@ && super::stages::is_folded(
            c.args@[1],
        )
    }
}

/// What such an aggregate gives of this many rows.
pub(super) open spec fn shown_fixed(c: Call, rows: Value) -> Value {
    let own = fixed_value(c.args@[0])->0;
    if c.name@ == "min"@ || c.name@ == "max"@ {
        own
    } else if c.name@ == "count_distinct"@ {
        Value::Int(
            if own is Missing {
                0
            } else {
                1
            },
        )
    } else if c.name@ == "count"@ {
        Value::Int(0)
    } else if c.name@ == "sum"@ {
        arithmetic(Operation::Multiply, own, rows)
    } else {
        as_double(own)
    }
}

/// Whether a term is worth what such an aggregate gives, where another is worth their number.
pub(super) open spec fn shows_fixed(c: Call, r: Term, counted: Term) -> bool {
    forall|w: World, at: Scope, n: int|
        stays_worth(w, counted, at, Value::Int(n)) ==> #[trigger] stays_worth(
            w,
            r,
            at,
            shown_fixed(c, Value::Int(n)),
        )
}

/// Whether a value is the constant that the first argument is.
pub(super) open spec fn is_fixed_val(of: Val, args: Seq<Expr>) -> bool {
    &&& args.len() > 0 && fixed_value(args[0]) is Some && column_in(of.term) is None
    &&& agrees_fixed(args[0]) ==> forall|cols: Columns| #[trigger] type_of(cols, args[0]) == of.ty
    &&& forall|w: World, at: Scope|
        #![trigger stays_worth(w, of.term, at, fixed_value(args[0])->0)]
        stays_worth(w, of.term, at, fixed_value(args[0])->0)
}

/// It says of the column of such a count what the aggregate does.
pub(super) proof fn lemma_fixed_flag(c: Call, r: Term, counted: Term, name: Text)
    requires
        fixes(c),
        shows_fixed(c, r, counted),
        forall|x: means::Term| #[trigger]
            says_term(counted.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        says_flag(r.formal(), c, name),
{
    reveal_with_fuel(one, 2);
    letters!["min" "max" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg"];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies is_flag(
        x,
        c,
        name,
    ) by {
        assert forall|w: World, at: Scope, n: int|
            column(Value::Map(at.row), name) == Value::Int(n) implies #[trigger] term_gives(
            w,
            x,
            at,
            one(shown(c, Value::Int(n))),
        ) by {
            let v = Value::Int(n);
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                w,
                counted,
                here,
                v,
            ) by {
                assert forall|y: means::Term| #[trigger]
                    says_term(counted.formal(), y) implies term_gives(w, y, here, v) by {
                    lemma_plain_gives(w, y, here, v);
                }
            }
            assert(stays_worth(w, counted, at, v));
            assert(stays_worth(w, r, at, shown_fixed(c, v)));
            assert(elsewhere(at, at));
            assert(worth(w, r, at, shown_fixed(c, v)));
            assert(one(shown(c, v)) == shown_fixed(c, v));
        }
    }
}

/// The digits of a number that the query writes, its `-` with them.
pub(super) open spec fn digits_in(of: Expr) -> Option<Text> {
    match of.says {
        Says::Number(s) => Some(s@),
        Says::Minus(x) => match x.says {
            Says::Number(s) => Some(seq!['-'] + s@),
            _ => None,
        },
        _ => None,
    }
}

/// The type of a number, as the lowering reads it, is the one it has in the query.
proof fn lemma_number_type(of: Expr, s: Text, k: Constant, ty: Ty)
    requires
        digits_in(of) == Some(s),
        number_says(s, k, ty),
        !refused(s),
    ensures
        agrees_fixed(of) ==> forall|cols: Columns| #[trigger] type_of(cols, of) == ty,
        value_in(k) == fixed_value(of),
{
    if of.says is Number {
        if k is Real && leading(s) == s.len() {
            lemma_leading(s);
        }
        assert(agrees_fixed(of) ==> number_literal_type(s) == ty);
    } else if agrees_fixed(of) {
        let digits = match of.says {
            Says::Minus(x) => match x.says {
                Says::Number(n) => n@,
                _ => s,
            },
            _ => s,
        };
        assert(s.skip(1) =~= digits);
        assert(unsigned(s) == digits);
        if k is Real {
            if leading(digits) == digits.len() {
                lemma_leading(digits);
                assert forall|i: int| 0 <= i < s.len() implies s[i] == '-' || '0' <= #[trigger] s[i]
                    <= '9' by {
                    if i > 0 {
                        assert(s[i] == digits[i - 1]);
                    }
                }
            }
        } else {
            assert(leading(digits) == digits.len());
            assert(k matches Constant::Int(n) && n == -(digits_value(digits) as int));
        }
        assert(number_literal_type(digits) == ty);
        reveal_with_fuel(type_of, 2);
    }
}

/// A constant beside the number of rows: their product is the sum.
proof fn lemma_sums(c: Call, of: Val, counted: Val, r: Val, room: bool)
    requires
        fixes(c),
        c.name@ == "sum"@,
        plain_worth(of, counted, r, Sign::Times, room),
        !(r.ty is Int),
        forall|w: World, at: Scope| #[trigger]
            stays_worth(w, of.term, at, fixed_value(c.args@[0])->0),
    ensures
        shows_fixed(c, r.term, counted.term),
{
    letters!["min" "max" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg"];
    reveal(plain_worth);
    let own = fixed_value(c.args@[0])->0;
    assert(one(own) == own);
    assert forall|w: World, at: Scope, n: int|
        stays_worth(w, counted.term, at, Value::Int(n)) implies #[trigger] stays_worth(
        w,
        r.term,
        at,
        shown_fixed(c, Value::Int(n)),
    ) by {
        assert(stays_worth(w, of.term, at, own));
        assert(one(Value::Int(n)) == Value::Int(n));
    }
}

/// A constant as a double is its mean and each of its percentiles.
proof fn lemma_means(c: Call, of: Term, r: Term, counted: Term)
    requires
        fixes(c),
        c.name@ == "avg"@ || c.name@ == "median"@ || c.name@ == "percentile"@ || c.name@
            == "weighted_avg"@,
        widened_of(of, r),
        forall|w: World, at: Scope| #[trigger] stays_worth(w, of, at, fixed_value(c.args@[0])->0),
    ensures
        shows_fixed(c, r, counted),
{
    letters!["min" "max" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg"];
    let own = fixed_value(c.args@[0])->0;
    assert forall|w: World, at: Scope, n: int|
        stays_worth(w, counted, at, Value::Int(n)) implies #[trigger] stays_worth(
        w,
        r,
        at,
        shown_fixed(c, Value::Int(n)),
    ) by {
        assert(stays_worth(w, of, at, own));
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            r,
            here,
            as_double(own),
        ) by {
            assert(worth(w, of, here, own));
        }
    }
}

} // verus!

/// The digits of a number that the query writes, its `-` with them.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(s) ==> digits_in(*of) == Some(s@),
        r is None ==> digits_in(*of) is None,
)]
fn digits_of(of: &Expr) -> Option<String> {
    match &of.says {
        Says::Number(s) => Some(s.clone()),
        Says::Minus(x) => match &x.says {
            Says::Number(s) => Some(negated_number(s)),
            _ => None,
        },
        _ => None,
    }
}

/// The value of such a constant, its type beside it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        fixed_value(*of) is Some ==> r is Some,
        r matches Some(v) ==> {
            &&& fixed_value(*of) is Some && column_in(v.term) is None
            &&& agrees_fixed(*of) ==> forall|cols: Columns| #[trigger] type_of(cols, *of) == v.ty
            &&& forall|w: World, at: Scope|
                #![trigger stays_worth(w, v.term, at, fixed_value(*of)->0)]
                stays_worth(w, v.term, at, fixed_value(*of)->0)
        },
)]
fn fixed(of: &Expr) -> Option<Val> {
    match &of.says {
        Says::Bool(b) => Some(constant(Constant::Bool(*b), Ty::Bool)),
        Says::Text(Some(s)) => Some(constant(Constant::Text(s.clone()), Ty::Text)),
        Says::Null => Some(constant(Constant::Missing, Ty::Null)),
        _ => {
            let digits = digits_of(of)?;
            let (number, ty) = number(&digits)?;
            proof! { lemma_number_type(*of, digits@, number, ty); }
            Some(constant(number, ty))
        }
    }
}

/// Whether an expression is such a constant, and not null.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == is_there(*of),
)]
pub(super) fn is_fixed(of: &Expr) -> bool {
    !matches!(of.says, Says::Null) && fixed(of).is_some()
}

/// Whether a constant is a number that a sum of it alone gives again.
#[verus_verify]
#[verus_spec(r =>
    ensures
        fixed_value(*of) is Some ==> r == (is_sound(fixed_value(*of)->0)
            || fixed_value(*of)->0 is Missing),
)]
fn is_number(of: &Expr) -> bool {
    if matches!(of.says, Says::Null) {
        return true;
    }
    match digits_of(of) {
        Some(digits) => match read_number(&digits) {
            Some(Read::Int(_)) => true,
            Some(Read::Real(bits)) => bits != 0x8000_0000_0000_0000,
            _ => false,
        },
        None => false,
    }
}

/// Whether an argument is a whole number that the query writes.
#[verus_verify]
#[verus_spec(r =>
    ensures
        is_precision(*of) ==> r,
)]
fn is_whole(of: &Expr) -> bool {
    match &of.says {
        Says::Number(s) => matches!(read_number(s), Some(Read::Int(_))),
        _ => false,
    }
}

/// The constant that an aggregate is worked out of; none where it is no such aggregate.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] fixes(c) && c.name@ == function@ && c.args@ == args@ ==> r is Some,
        r matches Some(v) ==> is_fixed_val(v, args@),
        forall|c: Call| #[trigger] counts_rows(c) && c.name@ == function@ && c.args@ == args@ && r is Some
            ==> fixes(c),
)]
pub(super) fn fixed_of(function: &str, args: &[Expr]) -> Option<Val> {
    proof! { letters!["count" "min" "max" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg"]; }
    let few = args.len() == 1;
    let two = args.len() == 2;
    if !few && !two {
        return None;
    }
    let of = fixed(&args[0])?;
    let none = few && function == "count" && matches!(args[0].says, Says::Null);
    let same = few && (function == "min" || function == "max");
    let one = function == "count_distinct" && (few || is_whole(&args[1]));
    let adds = few && (function == "sum" || function == "avg" || function == "median")
        || two && function == "percentile" && percent_of(&args[1]).is_some()
        || two && function == "weighted_avg" && is_folded(&args[1]);
    if none || same || one || adds && is_number(&args[0]) {
        Some(of)
    } else {
        None
    }
}

/// What the field gives, of the constant of its aggregate and of the number of rows.
#[verus_verify]
#[verus_spec(r =>
    requires
        is_fixed_val(of, args@),
    ensures
        r.one,
        column_in(r.term) is None,
        forall|c: Call| #[trigger] fixes(c) && c.name@ == function@ && c.args@ == args@
            ==> shows_fixed(c, r.term, counted),
        forall|c: Call, cols: Columns| #![trigger fixes(c), type_of(cols, args@[0])]
            fixes(c) && c.name@ == function@ && c.args@ == args@ && type_of(cols, args@[0]) == of.ty
                ==> r.ty == aggregate_type(cols, c),
)]
pub(super) fn fixed_column(function: &str, args: &[Expr], of: Val, counted: Term) -> Val {
    proof! {
        reveal_with_fuel(type_of, 2);
        letters!["min" "max" "count_distinct" "sum" "avg" "median" "percentile" "count" "weighted_avg"];
    }
    let whole = matches!(of.ty, Ty::Int | Ty::Long);
    let none = matches!(args[0].says, Says::Null);
    if function == "count" {
        return constant(Constant::Int(0), Ty::Long);
    }
    if function == "min" || function == "max" || none && function == "sum" {
        return Val::one(of.term, of.ty);
    }
    if function == "count_distinct" {
        let many = if none {
            Constant::Int(0)
        } else {
            Constant::Int(1)
        };
        return constant(many, Ty::Long);
    }
    if function == "sum" {
        let ty = if whole { Ty::Long } else { Ty::Double };
        let rows = Val::one(counted, Ty::Long);
        let r = plain_step(of, Sign::Times, rows, ty);
        proof! {
            let room = choose|room: bool| plain_worth(of, rows, r, Sign::Times, room);
            assert forall|c: Call| #[trigger] fixes(c) && c.name@ == function@ && c.args@ == args@
                implies shows_fixed(c, r.term, counted) by {
                lemma_sums(c, of, rows, r, room);
            }
        }
        return r;
    }
    let r = widened(of.term);
    proof! {
        assert forall|c: Call| #[trigger] fixes(c) && c.name@ == function@ && c.args@ == args@
            implies shows_fixed(c, r, counted) by {
            lemma_means(c, of.term, r, counted);
        }
    }
    Val::one(r, Ty::Double)
}
