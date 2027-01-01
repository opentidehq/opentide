//! `CEIL`, `FLOOR` and `ROUND`: a whole number is itself, and of anything else the row of
//! the profile for what is known of its type (`meaning::rounding_row`).

use opentide_esql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::ten_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::call::{boxed_call, row_holding, rows};
#[cfg(verus_keep_ghost)]
use super::call_proof::{
    args_worth, calls_scalar, gives_scalars, lemma_asked_stays, row_bare, row_worth,
};
use super::expr::{Lower, Stands, whole};
#[cfg(verus_keep_ghost)]
use super::expr_proof::{is_condition, lemma_bare_plain, lemma_same_state};
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, bare, cols_of, covered, everywhere, fits, gives_expr, int_of, keeps, proved,
    shaped, steady, typed, waits, whole_literal, worth_of, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits_call::{
    agrees_rounding, plain_row, proved_name, rounding_called, rounding_proved, rounding_rows,
    row_by, row_called,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{lemma_call_value, lemma_part};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{asks, worth};

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

/// Letters that the names of roundings are told apart by.
proof fn reveal_roundings()
    ensures
        "ceil"@ != "floor"@,
        "ceil"@ != "round"@,
        "floor"@ != "round"@,
{
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    assert("ceil"@.len() == 4 && "floor"@.len() == 5 && "round"@.len() == 5);
    assert("floor"@[0] == 'f' && "round"@[0] == 'r');
}

/// A rounding is none of the other functions that are told apart by name.
proof fn lemma_rounding_name(name: Text, args: nat)
    requires
        rounding_called(name, args),
    ensures
        name != "case"@,
        !meaning::is_full_text(name),
        name.len() > 0 && name[0] != '?',
        name != "to_lower"@ && name != "to_upper"@,
        !row_called(name, args),
{
    reveal_roundings();
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("case");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("sqrt");
    reveal_strlit("log10");
    reveal_strlit("length");
    reveal_strlit("byte_length");
    reveal_strlit("bit_length");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("mv_count");
    reveal_strlit("signum");
    reveal_strlit("mv_avg");
    reveal_strlit("atan2");
    reveal_strlit("pow");
    reveal_strlit("left");
    reveal_strlit("mv_concat");
    reveal_strlit("right");
    reveal_strlit("concat");
}

/// The type of a rounding is the one of its first argument.
proof fn lemma_rounding_type(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        rounding_called(c.name@, c.args@.len()),
    ensures
        meaning::type_of(cols, of) == meaning::type_of(cols, c.args@[0]),
        c.args@.len() == 2 ==> meaning::single(cols, of),
        meaning::single(cols, c.args@[0]) || meaning::type_of(cols, of) is Double ==> c.args@.len()
            == 2 || meaning::single(cols, of),
{
    lemma_rounding_name(c.name@, c.args@.len());
    reveal_roundings();
    reveal_with_fuel(meaning::type_of, 2);
    reveal_with_fuel(meaning::types_to, 3);
    reveal_with_fuel(meaning::single, 2);
    reveal_with_fuel(meaning::singles_to, 3);
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("coalesce");
    reveal_strlit("case");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_long");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_double");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
    reveal_strlit("to_date_nanos");
    if c.args@.len() == 1 {
        assert(meaning::singles_to(cols, of, 1) == meaning::single_at(cols, of, 0));
        assert(meaning::single_at(cols, of, 0) == meaning::single(cols, c.args@[0]));
    }
    let types = meaning::types_to(cols, of, c.args@.len());
    assert(types.len() == c.args@.len());
    assert(types[0] == meaning::type_of(cols, c.args@[0]));
    if c.args@.len() == 1 {
        let t = types[0];
        assert(types =~= seq![t]);
        reveal_with_fuel(Seq::filter, 2);
        let known = types.filter(|t: Ty| !(t is Null));
        assert(types.drop_last() =~= Seq::empty());
        if !(t is Null) {
            assert(known =~= seq![t]);
        } else {
            assert(known =~= Seq::empty());
        }
    }
}

/// A whole number that a proved expression writes is a literal: a rounding of one is not
/// proved.
proof fn lemma_written_literal(of: Expr)
    requires
        proved(of),
    ensures
        meaning::whole_written(of) == whole_literal(of),
        whole_literal(of) is Some ==> meaning::row_free(of),
    decreases of,
{
    reveal_with_fuel(everywhere, 1);
    reveal_with_fuel(meaning::row_free, 3);
    assert(!waits(of));
    match of.says {
        Says::Call(c) => {
            if meaning::rounds(c.name@) && c.args@.len() == 1 {
                lemma_rounding_name(c.name@, 1);
                lemma_rounding_pending(c.name@);
                assert(rounding_proved(c.name@, c.args@));
                assert(proved(c.args@[0]));
                lemma_written_literal(c.args@[0]);
            }
        },
        _ => {},
    }
}

/// The name of a rounding is one of a row that is no box.
proof fn lemma_rounding_pending(name: Text)
    requires
        meaning::rounds(name),
    ensures
        super::fits_call::pending_name(name),
{
}

/// What the meaning of a call is where the call is a rounding.
#[verifier::spinoff_prover]
proof fn lemma_called_rounds(q: Asked, c: Call, args: Seq<Value>, types: Seq<Ty>, ids: Seq<Text>)
    requires
        c.kind is Scalar,
        rounding_called(c.name@, args.len()),
        types.len() == args.len(),
    ensures
        meaning::called(q, c, args, types, ids) == meaning::rounded(q, c, types[0], args),
{
    hide(meaning::rounded);
    hide(meaning::by_row);
    reveal(meaning::called);
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
}

/// What a rounding is worth, by its row.
proof fn lemma_rounding_value(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_called(c.name@, c.args@.len()),
        !written_only(c.args@[0]),
    ensures
        meaning::value(q, of) == meaning::rounded(
            q,
            c,
            meaning::type_of(q.cols, c.args@[0]),
            meaning::values_to(q, of, c.args@.len()),
        ),
        meaning::values_to(q, of, c.args@.len()).len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] meaning::values_to(q, of, c.args@.len())[i]
                == meaning::value(q, c.args@[i]),
{
    hide(meaning::value);
    hide(meaning::rounded);
    hide(meaning::by_row);
    lemma_rounding_name(c.name@, c.args@.len());
    lemma_call_value(q, of, c);
    let types = meaning::argument_types(q, c);
    assert(types.len() == c.args@.len());
    assert(types[0] == meaning::type_of(q.cols, c.args@[0]));
    lemma_called_rounds(
        q,
        c,
        meaning::values_to(q, of, c.args@.len()),
        types,
        meaning::argument_ids(q, c),
    );
}

/// A rounding that leaves its argument as it is.
#[verifier::spinoff_prover]
proof fn lemma_left(l: Lower<'_>, r: Val, name: Text, args: Seq<Expr>, stands: Stands)
    requires
        rounding_proved(name, args),
        gives_expr(l, r, args[0], stands),
        bare(l, r, args[0], stands),
        meaning::left_whole(r.ty, args.len() == 2),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    hide(gives_expr);
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        lemma_left_gives(l, r, of, c, stands);
        lemma_left_says(l, r, of, c, stands);
    }
}

/// [`lemma_left`] of the value.
#[verifier::spinoff_prover]
proof fn lemma_left_gives(l: Lower<'_>, r: Val, of: Expr, c: Call, stands: Stands)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_proved(c.name@, c.args@),
        gives_expr(l, r, c.args@[0], stands),
        bare(l, r, c.args@[0], stands),
        meaning::left_whole(r.ty, c.args@.len() == 2),
    ensures
        gives_expr(l, r, of, stands),
{
    hide(typed);
    hide(shaped);
    hide(worth_of);
    let cols = cols_of(l.env);
    lemma_left_worth(l, r, of, c, stands);
    if l.aggs is None && typed(cols, of) {
        lemma_part_typed(cols, of, c);
        lemma_left_shaped(cols, r, of, c);
    }
}

/// [`lemma_left`] of the value at every place.
#[verifier::spinoff_prover]
proof fn lemma_left_worth(l: Lower<'_>, r: Val, of: Expr, c: Call, stands: Stands)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_proved(c.name@, c.args@),
        gives_expr(l, r, c.args@[0], stands),
        bare(l, r, c.args@[0], stands),
        meaning::left_whole(r.ty, c.args@.len() == 2),
    ensures
        worth_of(l, r, of, stands),
{
    hide(gives_expr);
    hide(rounding_proved);
    hide(fits);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
        #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
        &&& stays_worth(w, r.term, at, meaning::value(q, of))
        &&& r.one ==> !(meaning::value(q, of) is List)
    } by {
        lemma_left_at(l, r, of, c, stands, q, w, at);
    }
}

/// [`lemma_left`] of what it says as a condition.
#[verifier::spinoff_prover]
proof fn lemma_left_says(l: Lower<'_>, r: Val, of: Expr, c: Call, stands: Stands)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_proved(c.name@, c.args@),
        gives_expr(l, r, c.args@[0], stands),
        bare(l, r, c.args@[0], stands),
        meaning::left_whole(r.ty, c.args@.len() == 2),
    ensures
        bare(l, r, of, stands),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    reveal(bare);
    assert(!is_condition(c.args@[0]));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger super::fits::const_agrees(r.term.formal(), meaning::value(q, of)), fits(l, q, w, at)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ) implies super::fits::const_agrees(r.term.formal(), meaning::value(q, of)) by {
        lemma_left_at(l, r, of, c, stands, q, w, at);
    }
    assert forall|p: Predicate, q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))]
        get(r.term.formal(), "bool"@) == Some(p.formal()) && fits(l, q, w, at) && covered(
            q,
            stands.choosing,
            of,
        ) && steady(q, stands, of) implies stays_truth(
        w,
        p,
        at,
        meaning::as_truth(meaning::value(q, of)),
    ) by {
        lemma_left_at(l, r, of, c, stands, q, w, at);
        assert(stays_truth(w, p, at, meaning::as_truth(meaning::value(q, c.args@[0]))));
    }
}

/// A number that the query writes, where a proved rounding is said to be it: that is never
/// so, since no rounding of a constant is proved.
#[verifier::spinoff_prover]
proof fn lemma_literal(l: Lower<'_>, r: Val, name: Text, args: Seq<Expr>, stands: Stands)
    requires
        rounding_proved(name, args),
        gives_expr(l, r, args[0], stands),
        bare(l, r, args[0], stands),
        int_of(r) is Some,
    ensures
        gives_scalars(l, r, name, args, stands),
{
    hide(covered);
    hide(steady);
    hide(meaning::value);
    let x = args[0];
    let cols = cols_of(l.env);
    assert(!written_only(x));
    assert(!(l.aggs is None && typed(cols, x))) by {
        reveal_with_fuel(meaning::row_free, 2);
    }
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && typed(cols, of) {
            lemma_part_typed(cols, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies false by {
            lemma_part(q, of, c, 0, stands);
        }
        reveal(bare);
        assert(!is_condition(x));
        assert(gives_expr(l, r, of, stands));
        assert(bare(l, r, of, stands));
    }
}

/// The first argument of a typed call is typed.
proof fn lemma_part_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.args@.len() > 0,
        typed(cols, of),
    ensures
        typed(cols, c.args@[0]),
{
    let x = c.args@[0];
}

/// What is known of a rounding that is its argument.
proof fn lemma_left_shaped(cols: meaning::Columns, r: Val, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        rounding_proved(c.name@, c.args@),
        shaped(cols, r, c.args@[0]),
        meaning::left_whole(r.ty, c.args@.len() == 2),
    ensures
        shaped(cols, r, of),
{
    lemma_rounding_type(cols, of, c);
    reveal_with_fuel(meaning::row_free, 2);
}

/// [`lemma_left`] at one place.
#[verifier::spinoff_prover]
proof fn lemma_left_at(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    c: Call,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_proved(c.name@, c.args@),
        gives_expr(l, r, c.args@[0], stands),
        bare(l, r, c.args@[0], stands),
        meaning::left_whole(r.ty, c.args@.len() == 2),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
        super::fits::const_agrees(r.term.formal(), meaning::value(q, of)),
        meaning::value(q, of) == meaning::value(q, c.args@[0]),
        covered(q, stands.choosing, c.args@[0]),
        steady(q, stands, c.args@[0]),
{
    hide(covered);
    hide(steady);
    hide(meaning::value);
    let x = c.args@[0];
    assert(!written_only(x));
    lemma_part(q, of, c, 0, stands);
    lemma_rounding_value(q, of, c);
    assert(shaped(q.cols, r, x));
    assert(meaning::value(q, of) == meaning::value(q, x));
    assert(stays_worth(w, r.term, at, meaning::value(q, x)));
    lemma_left_bare(l, r, x, stands, q, w, at);
}

/// What rows of a rounding are given: the number, and the power of ten.
spec fn given_to(given: Seq<Val>, of: Val, digits: Option<int>) -> bool {
    match digits {
        Some(d) if 0 < d <= 15 && !meaning::whole_type(of.ty) => {
            &&& given.len() == 2
            &&& given[0].term.formal() == of.term.formal()
            &&& plainly(given[1].term.formal())
            &&& forall|w: World, at: Scope| #[trigger]
                worth(w, given[1].term, at, Value::Int(ten_to(d as nat) as int))
        },
        _ => given.len() == 1 && given[0].term.formal() == of.term.formal(),
    }
}

/// A rounding by its row, or asked of the engine.
#[verifier::spinoff_prover]
proof fn lemma_rounded(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    values: Seq<Val>,
    given: Seq<Val>,
    digits: Option<int>,
    asked: bool,
    stands: Stands,
)
    requires
        rounding_proved(name, args),
        all_proved(args),
        rounding_rows(),
        values.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> gives_expr(l, #[trigger] values[i], args[i], stands),
        !meaning::left_whole(values[0].ty, args.len() == 2),
        digits == (if args.len() == 2 {
            int_of(values[1])
        } else {
            None
        }),
        !asked ==> given_to(given, values[0], digits),
        r.ty == values[0].ty,
        r.one == (args.len() == 2 || values[0].one || values[0].ty is Double),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        get(r.term.formal(), "bool"@) is None,
        asked ==> forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(
                x,
                meaning::upper(name),
                values.map_values(|x: Val| x.term),
            ),
        !asked ==> (meaning::rounding_row(name, values[0].ty, args.len() == 2, digits) matches Some(
            (of, row),
        ) && row_by(of, row) is Some && row_worth(row_by(of, row)->0, given, r.term)),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    let cols = cols_of(l.env);
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        assert(!written_only(of));
        assert(!written_only(args[0]));
        assert(gives_expr(l, values[0], args[0], stands));
        if l.aggs is None && typed(cols, of) {
            assert(typed(cols, args[0])) by {
                reveal_with_fuel(everywhere, 1);
            }
            lemma_rounding_type(cols, of, c);
            assert(shaped(cols, values[0], args[0]));
            assert(shaped(cols, r, of));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            lemma_rounded_at(l, r, of, c, values, given, digits, asked, stands, q, w, at);
        }
        lemma_bare_plain(l, r, of, stands);
    }
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_rounded_at(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    c: Call,
    values: Seq<Val>,
    given: Seq<Val>,
    digits: Option<int>,
    asked: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        rounding_proved(c.name@, c.args@),
        all_proved(c.args@),
        rounding_rows(),
        values.len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> gives_expr(l, #[trigger] values[i], c.args@[i], stands),
        !meaning::left_whole(values[0].ty, c.args@.len() == 2),
        digits == (if c.args@.len() == 2 {
            int_of(values[1])
        } else {
            None
        }),
        !asked ==> given_to(given, values[0], digits),
        r.one ==> c.args@.len() == 2 || values[0].one || values[0].ty is Double,
        asked ==> forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(
                x,
                meaning::upper(c.name@),
                values.map_values(|x: Val| x.term),
            ),
        !asked ==> (meaning::rounding_row(
            c.name@,
            values[0].ty,
            c.args@.len() == 2,
            digits,
        ) matches Some((of, row)) && row_by(of, row) is Some && row_worth(
            row_by(of, row)->0,
            given,
            r.term,
        )),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(meaning::value);
    let n = c.args@.len();
    let several = n == 2;
    let vs = meaning::values_to(q, of, n);
    let x = c.args@[0];
    lemma_agrees_rounding(q, stands.choosing, of);
    lemma_rounding_value(q, of, c);
    assert forall|i: int| 0 <= i < n implies {
        &&& plainly((#[trigger] values[i]).term.formal())
        &&& stays_worth(w, values[i].term, at, vs[i])
        &&& shaped(q.cols, values[i], c.args@[i])
        &&& values[i].one ==> !(vs[i] is List)
    } by {
        assert(gives_expr(l, values[i], c.args@[i], stands));
        assert(!written_only(c.args@[i]));
        lemma_part(q, of, c, i, stands);
        assert(stays_worth(w, values[i].term, at, meaning::value(q, c.args@[i])));
    }
    let t = values[0].ty;
    assert(t == meaning::type_of(q.cols, x));
    let given_value = meaning::value(q, of);
    assert(!(given_value is List && r.one)) by {
        reveal(agrees_rounding);
    }
    if asked {
        assert(args_worth(w, values, at, vs));
        lemma_asked_stays(w, r.term, at, meaning::upper(c.name@), values, vs);
        reveal(agrees_rounding);
    } else {
        if several {
            assert(proved(c.args@[1]));
            lemma_written_literal(c.args@[1]);
            lemma_written_place(c);
        }
        let (kind, row) = meaning::rounding_row(c.name@, t, several, digits)->0;
        assert(plain_row(kind, row));
        let passed = meaning::rounding_args(t, vs[0], digits);
        lemma_given_worth(w, given, values[0], digits, at, vs[0]);
        assert(given_value == meaning::by_row(q.env, q.own, q.now, kind, row, passed));
        assert(args_worth(w, given, at, passed));
    }
}

/// What [`agrees_rounding`] says holds of a covered expression.
proof fn lemma_agrees_rounding(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
    ensures
        agrees_rounding(q, of),
{
    hide(meaning::value);
}

/// The decimals that a `ROUND` writes are its second argument's.
proof fn lemma_written_place(c: Call)
    requires
        c.args@.len() == 2,
        !written_only(c.args@[1]),
    ensures
        meaning::written_whole(c, 1) == meaning::whole_written(c.args@[1]),
{
}

/// What a row of a rounding is given is worth what the meaning gives it.
proof fn lemma_given_worth(
    w: World,
    given: Seq<Val>,
    of: Val,
    digits: Option<int>,
    at: Scope,
    v: Value,
)
    requires
        given_to(given, of, digits),
        plainly(of.term.formal()),
        stays_worth(w, of.term, at, v),
    ensures
        args_worth(w, given, at, meaning::rounding_args(of.ty, v, digits)),
{
    let passed = meaning::rounding_args(of.ty, v, digits);
    assert(given.len() == passed.len());
    assert forall|i: int| 0 <= i < given.len() implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(w, given[i].term, at, passed[i]) by {
        if i == 0 {
            lemma_same_formal(w, of.term, given[0].term, at, v);
        }
    }
}

/// A value reads its term by what is written.
proof fn lemma_same_formal(w: World, x: Term, y: Term, at: Scope, v: Value)
    requires
        x.formal() == y.formal(),
        stays_worth(w, x, at, v),
    ensures
        stays_worth(w, y, at, v),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, y, here, v) by {
        assert(worth(w, x, here, v));
    }
}

/// What [`bare`] says of an argument that is no condition, at one place.
proof fn lemma_left_bare(
    l: Lower<'_>,
    r: Val,
    x: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        bare(l, r, x, stands),
        stays_worth(w, r.term, at, meaning::value(q, x)),
        fits(l, q, w, at),
        covered(q, stands.choosing, x),
        steady(q, stands, x),
        !is_condition(x),
    ensures
        super::fits::const_agrees(r.term.formal(), meaning::value(q, x)),
{
    hide(covered);
    hide(steady);
    hide(meaning::value);
    reveal(bare);
}

} // verus!

/// Whether a call is a rounding ([`rounding_called`]).
#[verus_spec(r =>
    ensures
        r == rounding_called(name@, args as nat),
)]
pub(super) fn is_rounding(name: &str, args: usize) -> bool {
    proof! {
        reveal_strlit("ceil");
        reveal_strlit("floor");
        reveal_strlit("round");
    }
    args == 1 && (name == "ceil" || name == "floor" || name == "round")
        || args == 2 && name == "round"
}

/// Ten to the power of `digits`.
#[verus_spec(r =>
    requires
        0 <= digits <= 15,
    ensures
        r == ten_to(digits as nat),
)]
fn power_of_ten(digits: i64) -> i64 {
    proof! {
        assert(ten_to(15) == 1_000_000_000_000_000) by (compute);
    }
    let mut power: i64 = 1;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= digits <= 15,
            power == ten_to(n as nat),
            1 <= power <= 1_000_000_000_000_000,
            ten_to(15) == 1_000_000_000_000_000,
        decreases digits - n,
    ))]
    while n < digits {
        proof! {
            reveal_with_fuel(ten_to, 2);
            lemma_ten_grows((n + 1) as nat, 15);
        }
        power *= 10;
        n += 1;
    }
    power
}

/// The row that says what a rounding gives (`meaning::rounding_row`).
#[verus_spec(r =>
    ensures
        match r {
            Some((of, row)) => meaning::rounding_row(name@, ty, several, wide(digits)) == Some((of@, row@)),
            None => meaning::rounding_row(name@, ty, several, wide(digits)) is None,
        },
)]
pub(super) fn rounding_row(
    name: &str,
    ty: Ty,
    several: bool,
    digits: Option<i64>,
) -> Option<(&'static str, &'static str)> {
    let open = matches!(ty, Ty::Unknown);
    let whole = matches!(ty, Ty::Int | Ty::Long);
    if several {
        let digits = digits?;
        if digits < 0 || digits > 15 && !whole {
            return None;
        }
        let row = if whole {
            "round_whole"
        } else if digits == 0 {
            if open {
                "round_one_open"
            } else {
                "round_double"
            }
        } else if open {
            "round_at_open"
        } else {
            "round_at_double"
        };
        return Some(("operator", row));
    }
    Some(if name == "ceil" {
        if open {
            ("operator", "ceil_open")
        } else {
            ("function", "ceil")
        }
    } else if name == "floor" {
        if open {
            ("operator", "floor_open")
        } else {
            ("function", "floor")
        }
    } else if open {
        ("operator", "round_open")
    } else {
        ("operator", "round_double")
    })
}

verus! {

/// Decimals as the meaning reads them.
pub(super) open spec fn wide(digits: Option<i64>) -> Option<int> {
    match digits {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// A power of ten grows with its decimals.
proof fn lemma_ten_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        ten_to(a) <= ten_to(b),
    decreases b - a,
{
    reveal_with_fuel(ten_to, 2);
    if a < b {
        lemma_ten_grows(a, (b - 1) as nat);
    }
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `CEIL`, `FLOOR` and `ROUND`. Asked of the engine where the query does not write the
    /// decimals, or writes some below 0 or, but for a whole number, above 15, and where the row's expression is too large.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            rounding_called(function@, args@.len()),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) && proved_name(function@, args@) ==> gives_scalars(*old(self), r, function@, args@, stands),
    )]
    pub(super) fn rounded(&mut self, function: &str, args: &[Expr], stands: Stands) -> Val {
        let of = self.value(&args[0], stands);
        proof_decl! {
            let ghost said = all_proved(args@) && proved_name(function@, args@);
            let ghost first = of;
            let ghost second = *self;
        }
        proof! {
            if said {
                lemma_rounding_name(function@, args@.len());
                lemma_rounding_pending(function@);
                assert(proved(args@[0]));
            }
        }
        let several = args.len() == 2;
        let is_whole = matches!(of.ty, Ty::Int | Ty::Long);
        if matches!(of.ty, Ty::Null) || is_whole && !several {
            proof! {
                if said {
                    lemma_left(*old(self), of, function@, args@, stands);
                }
            }
            return of;
        }
        let ty = of.ty;
        let one = several || of.one || matches!(ty, Ty::Double);
        let mut digits = None;
        let mut second_argument = None;
        if several {
            let power = self.value(&args[1], stands);
            proof! {
                if said {
                    assert(proved(args@[1]));
                    lemma_same_state(*old(self), second, power, args@[1], stands);
                }
            }
            digits = power.int();
            // A number that the query writes stays one that it writes, for a function around
            // it that needs one: `SUBSTRING(s, ROUND(2, 0))`.
            if is_whole && of.int().is_some() && matches!(digits, Some(0..)) {
                proof! {
                    if said {
                        lemma_literal(*old(self), of, function@, args@, stands);
                    }
                }
                return of;
            }
            second_argument = Some(power);
        }
        let again = of.again();
        let mut values = vec![of];
        if let Some(power) = second_argument {
            values.push(power);
        }
        let row = rounding_row(function, ty, several, digits);
        let mut given = vec![again];
        let power = match digits {
            Some(n) if 0 < n && n <= 15 && !is_whole => Some(power_of_ten(n)),
            _ => None,
        };
        if let Some(power) = power {
            given.push(Val::one(whole(power), Ty::Long));
        }
        proof_decl! {
            let ghost all = values@;
            let ghost passed = given@;
        }
        let profile = rows();
        let filled = match row {
            Some((of, name)) => match profile.row(of, name) {
                Some(row) => row_holding(row, &given),
                None => None,
            },
            None => None,
        };
        proof_decl! { let ghost asked = filled is None; }
        let term = match filled {
            Some(of) => of,
            None => boxed_call(function, values),
        };
        let r = Val { term, ty, one };
        proof! {
            if said {
                assert(all[0] == first);
                // Decimals that are not read (`Val::int`) leave the question to the engine.
                let said_digits = if several { int_of(all[1]) } else { None };
                assert(!asked ==> said_digits == wide(digits));
                assert(given_to(passed, first, wide(digits)));
                lemma_rounded(*old(self), r, function@, args@, all, passed, said_digits, asked, stands);
            }
        }
        r
    }
}
