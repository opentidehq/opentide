//! What `min` and `max` give when their arguments are what the meaning says: the first of the
//! best of every value of every argument, a number before a text.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken, lemma_call_is, lemma_held_settled};
#[cfg(verus_keep_ghost)]
use super::chosen_said::{columns_of, is_one_of, nulls_empty, told_vals, types_in};
#[cfg(verus_keep_ghost)]
use super::doubles::{SIGN, lemma_same_double};
#[cfg(verus_keep_ghost)]
use super::extremes::{counts, first_best, joined_up, picked_of, stand};
#[cfg(verus_keep_ghost)]
use super::numbers_said::lemma_given;
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_numbers, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::{
    lemma_no_list, lemma_side, lemma_types, may_be_number, may_be_text, of_a_list, side,
};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, has, made_said, told_condition, told_covered, told_known, told_made,
    told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_has_text, over_each};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{as_ranked, best, candidates, extreme_of, given, ranked};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, items, several, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{
    Checked, call_type, column, function_column, known, one_of, picked,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, is_of, plain};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, fraction, is_finite, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, listed, numbers, one, scaled, two_to};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The calls of `min` and `max`.
pub(in crate::spl) open spec fn is_extreme(name: Text, args: Seq<Expr>) -> bool {
    (name == "min"@ || name == "max"@) && args.len() >= 1
}

// ---- What is said of the values
/// Whether a value is no whole number beyond 64 bits and no double without a value.
pub(in crate::spl) open spec fn is_held(v: Value) -> bool {
    match number(plain(v)) {
        Some(Value::Int(n)) => fits(n),
        Some(Value::Real(bits)) => is_finite(bits),
        _ => true,
    }
}

/// Whether each value of each argument is held, and no more of them than an `i64` counts.
pub(in crate::spl) open spec fn are_held(args: Seq<Meant>) -> bool {
    &&& fits(candidates(args).len() as int)
    &&& forall|i: int, j: int|
        #![trigger items(args[i])[j]]
        0 <= i < args.len() && 0 <= j < items(args[i]).len() ==> is_held(items(args[i])[j])
}

/// The values of one argument among which `min` and `max` choose.
pub(super) open spec fn these_of(a: Meant) -> Seq<Meant> {
    if several(a) {
        items(a).map_values(|v: Value| Meant { v, ty: Ty::Field })
    } else if gone(a) {
        Seq::empty()
    } else {
        seq![a]
    }
}

/// What a value counts as: the number it reads as, else its text.
pub(super) open spec fn rank_of(m: Meant) -> Value {
    match as_ranked(m) {
        Some(x) => x,
        None => Value::Str(text_in(m.v)),
    }
}

/// Values stand as what they count as does.
#[verifier::spinoff_prover]
proof fn lemma_ranked(a: Meant, b: Meant)
    ensures
        ranked(a, b) == stand(rank_of(a), rank_of(b)),
        counts(rank_of(a)),
{
    let k = two_to(1074) as int;
    opentide_semantics::one_double::lemma_two_grows(1074, 1074);
    if let (Some(x), Some(y)) = (as_ranked(a), as_ranked(b)) {
        let ((n, d), (m, e)) = (fraction(x), fraction(y));
        assert(x is Int || x is Real);
        assert(y is Int || y is Real);
        assert(numbers(n * e, m * d) == numbers(
            if x is Int {
                n * k
            } else {
                n
            },
            if y is Int {
                m * k
            } else {
                m
            },
        )) by (nonlinear_arith)
            requires
                k > 0,
                d == (if x is Int {
                    1
                } else {
                    k
                }),
                e == (if y is Int {
                    1
                } else {
                    k
                }),
        ;
    }
}

/// Whether some values count as these do, one by one.
pub(super) open spec fn alike(ranks: Seq<Value>, of: Seq<Meant>) -> bool {
    &&& ranks.len() == of.len()
    &&& forall|i: int|
        #![trigger ranks[i]]
        0 <= i < ranks.len() ==> counts(ranks[i]) && key(ranks[i]) == key(rank_of(of[i]))
}

/// The best is the one whose rank is.
#[verifier::spinoff_prover]
proof fn lemma_best(ranks: Seq<Value>, of: Seq<Meant>, greatest: bool)
    requires
        alike(ranks, of),
        of.len() > 0,
    ensures
        best(of, greatest) == of[first_best(ranks, greatest)],
        0 <= first_best(ranks, greatest) < of.len(),
    decreases of.len(),
{
    hide(ranked);
    hide(rank_of);
    if of.len() > 1 {
        let (less, rest) = (ranks.drop_last(), of.drop_last());
        assert forall|i: int| 0 <= i < less.len() implies counts(#[trigger] less[i]) && key(less[i])
            == key(rank_of(rest[i])) by {
            assert(less[i] == ranks[i]);
        }
        lemma_best(less, rest, greatest);
        let k = first_best(less, greatest);
        assert(rest[k] == of[k]);
        lemma_ranked(of.last(), of[k]);
        assert(counts(ranks[k]) && counts(ranks[ranks.len() - 1]));
    }
}

// ---- The values of every argument in one list
/// What one more value adds to the list.
#[verifier::spinoff_prover]
proof fn lemma_one_more(values: Seq<Value>)
    requires
        values.len() > 0,
    ensures
        joined_up(values) == present(listed(values[0])) + joined_up(values.skip(1)),
{
    let all = values.map_values(|v: Value| listed(v));
    let rest = values.skip(1).map_values(|v: Value| listed(v));
    assert(all.drop_first() =~= rest);
    assert(all.first() == listed(values[0]));
    assert(all.flatten() == all.first() + all.drop_first().flatten());
    Seq::filter_distributes_over_add(listed(values[0]), rest.flatten(), |v: Value| !(v is Missing));
}

/// The list of all of them is that of the candidates.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_values(args: Seq<Meant>, values: Seq<Value>)
    requires
        args.len() == values.len(),
        forall|i: int|
            0 <= i < args.len() ==> present(listed(#[trigger] values[i])) == these_of(
                args[i],
            ).map_values(|m: Meant| plain(m.v)),
    ensures
        joined_up(values) =~= candidates(args).map_values(|m: Meant| plain(m.v)),
    decreases args.len(),
{
    if args.len() > 0 {
        let (rest, less) = (args.skip(1), values.skip(1));
        assert forall|i: int| 0 <= i < rest.len() implies present(listed(#[trigger] less[i]))
            == these_of(rest[i]).map_values(|m: Meant| plain(m.v)) by {
            assert(less[i] == values[i + 1]);
        }
        lemma_all_values(rest, less);
        lemma_one_more(values);
        assert(candidates(args) == these_of(args[0]) + candidates(rest));
        assert(present(listed(values[0])) == these_of(args[0]).map_values(|m: Meant| plain(m.v)));
    } else {
        assert(values.map_values(|v: Value| listed(v)) =~= Seq::empty());
        reveal(Seq::filter);
    }
}

/// And so of what they count as.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_ranks(args: Seq<Meant>, ranks: Seq<Value>)
    requires
        args.len() == ranks.len(),
        forall|i: int|
            0 <= i < args.len() ==> alike(present(listed(#[trigger] ranks[i])), these_of(args[i])),
    ensures
        alike(joined_up(ranks), candidates(args)),
    decreases args.len(),
{
    hide(these_of);
    if args.len() > 0 {
        let (rest, less) = (args.skip(1), ranks.skip(1));
        assert forall|i: int| 0 <= i < rest.len() implies alike(
            present(listed(#[trigger] less[i])),
            these_of(rest[i]),
        ) by {
            assert(less[i] == ranks[i + 1]);
        }
        lemma_all_ranks(rest, less);
        lemma_one_more(ranks);
        let (first, others) = (present(listed(ranks[0])), joined_up(less));
        assert(candidates(args) == these_of(args[0]) + candidates(rest)) by {
            reveal(these_of);
        }
        assert(alike(first, these_of(args[0])));
        let all = first + others;
        assert forall|i: int| #![trigger all[i]] 0 <= i < all.len() implies counts(all[i]) && key(
            all[i],
        ) == key(rank_of(candidates(args)[i])) by {
            if i < first.len() {
                assert(all[i] == first[i]);
            } else {
                assert(all[i] == others[i - first.len()]);
            }
        }
    } else {
        assert(ranks.map_values(|v: Value| listed(v)) =~= Seq::empty());
        reveal(Seq::filter);
    }
}

/// So the best of the list is what the meaning gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_extreme(
    args: Seq<Meant>,
    values: Seq<Value>,
    ranks: Seq<Value>,
    greatest: bool,
)
    requires
        values == candidates(args).map_values(|m: Meant| plain(m.v)),
        alike(ranks, candidates(args)),
    ensures
        picked_of(values, ranks, greatest) == extreme_of(candidates(args), greatest).v,
{
    let of = candidates(args);
    if of.len() > 0 {
        lemma_best(ranks, of, greatest);
    }
}

// ---- One argument
/// Whether only a row says how one is read: a text that a function makes is no number, and in
/// a list each is.
pub(super) open spec fn by_row(x: Val) -> bool {
    may_be_text(x) && (x.types.field || may_be_number(x) || x.list)
}

/// The values of a side are those among which is chosen.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_values(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        present(listed(side(a))) =~= these_of(a).map_values(|m: Meant| plain(m.v)),
{
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    let v = side(a);
    reveal(Seq::filter);
    if let Value::List(all) = a.v {
        assert forall|i: int| 0 <= i < all.len() implies !((#[trigger] all[i]) is Missing) && plain(
            all[i],
        ) == all[i] by {
            assert(of_a_list(all[i]));
        }
        lemma_all_present(all);
    } else if a.v is Missing {
        lemma_present_none();
    } else {
        lemma_all_present(seq![v]);
    }
}

/// Values that are all there are all kept.
pub(super) proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is Missing) by {
            assert(rest[i] == of[i]);
        }
        lemma_all_present(rest);
        assert(!(of[of.len() - 1] is Missing));
        assert(rest.push(of.last()) =~= of);
    } else {
        assert(of =~= Seq::empty());
    }
}

/// Nothing is not kept.
pub(super) proof fn lemma_present_none()
    ensures
        present(seq![Value::Missing]) == Seq::<Value>::empty(),
{
    reveal(Seq::filter);
    let of = seq![Value::Missing];
    assert(of.drop_last() =~= Seq::empty());
    assert(of.last() is Missing);
    reveal_with_fuel(Seq::filter, 2);
}

/// What a value of a field, or a number, counts as, as a module has it.
pub(super) open spec fn counted(v: Value) -> Value {
    let read = arithmetic(Operation::Multiply, v, Value::Int(1));
    if read is Missing {
        as_kind(v, crate::words::Kind::Str, None)
    } else {
        read
    }
}

/// It is the number that it reads as, or its text.
#[verifier::spinoff_prover]
proof fn lemma_counted(m: Meant)
    requires
        m.ty is Num || m.ty is Field,
        of_a_list(plain(m.v)),
        is_held(m.v),
    ensures
        counts(counted(plain(m.v))),
        key(counted(plain(m.v))) == key(rank_of(m)),
        !(counted(plain(m.v)) is Missing),
{
    let v = plain(m.v);
    assert(one(v) == v);
    assert(one(Value::Int(1)) == Value::Int(1));
    lemma_has_text(v);
    if let Some(x) = number(v) {
        assert(x is Int || x is Real);
        if let Value::Real(bits) = x {
            lemma_same_double(bits);
            assert(fraction(x).0 * 1 == fraction(x).0);
            assert(fraction(x).1 * 1 == fraction(x).1);
        }
    }
}

/// What each value of a side counts as, by the list of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_counted(
    x: Val,
    w: World,
    at: Scope,
    a: Meant,
    args: Seq<Meant>,
    i: int,
)
    requires
        told_val(x, w, at, a),
        !may_be_text(x),
        0 <= i < args.len(),
        args[i] == a,
        are_held(args),
    ensures
        alike(present(listed(over_each(side(a), |v: Value| counted(v)))), these_of(a)),
{
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    let v = side(a);
    let f = |v: Value| counted(v);
    if a.v is Missing {
        lemma_present_none();
        assert(listed(Value::Missing) =~= seq![Value::Missing]);
    } else {
        let of = these_of(a);
        let made = listed(v).map_values(f);
        assert forall|j: int| 0 <= j < made.len() implies counts(#[trigger] made[j]) && key(made[j])
            == key(rank_of(of[j])) && !(made[j] is Missing) by {
            assert(is_held(items(args[i])[j]));
            if let Value::List(all) = a.v {
                assert(of_a_list(all[j]));
            } else {
                lemma_types(x, w, at, a);
                assert(listed(a.v)[0] == a.v);
                assert(is_of(x.kind, listed(a.v)[0]));
            }
            lemma_counted(of[j]);
        }
        lemma_all_present(made);
        lemma_all_present(present(made));
    }
}

/// A number that is computed or a text that is made counts as it is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_itself(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !x.list,
        !x.types.field,
        !(may_be_text(x) && may_be_number(x)),
        may_be_text(x) ==> x.kind is Str,
    ensures
        alike(present(listed(side(a))), these_of(a)),
{
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    let v = side(a);
    if a.v is Missing {
        lemma_present_none();
    } else {
        lemma_types(x, w, at, a);
        assert(listed(a.v)[0] == a.v);
        assert(is_of(x.kind, listed(a.v)[0]));
        lemma_all_present(seq![v]);
        assert(listed(v) =~= seq![v]);
        lemma_has_text(v);
        assert(present(listed(v))[0] == v);
    }
}

/// One of a list of numbers is a text to Splunk, and counts as that.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_text(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !x.list,
        !x.types.field,
        !may_be_number(x),
    ensures
        alike(present(listed(as_kind(side(a), crate::words::Kind::Str, None))), these_of(a)),
{
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    let v = side(a);
    lemma_has_text(v);
    let text = as_kind(v, crate::words::Kind::Str, None);
    if a.v is Missing {
        lemma_present_none();
        assert(listed(text) =~= seq![Value::Missing]);
    } else {
        lemma_types(x, w, at, a);
        assert(text == Value::Str(text_in(a.v)));
        lemma_all_present(seq![text]);
        assert(listed(text) =~= seq![text]);
        assert(present(listed(text))[0] == text);
    }
}

// ---- What a call is
/// Which argument a value is from.
#[verifier::spinoff_prover]
proof fn lemma_from(args: Seq<Meant>, j: int) -> (at: (int, int))
    requires
        0 <= j < candidates(args).len(),
    ensures
        0 <= at.0 < args.len(),
        0 <= at.1 < these_of(args[at.0]).len(),
        candidates(args)[j] == these_of(args[at.0])[at.1],
    decreases args.len(),
{
    let first = these_of(args[0]);
    assert(candidates(args) == first + candidates(args.skip(1)));
    if j < first.len() {
        (0, j)
    } else {
        let there = lemma_from(args.skip(1), j - first.len());
        assert(args.skip(1)[there.0] == args[there.0 + 1]);
        (there.0 + 1, there.1)
    }
}

/// The best is one of them.
proof fn lemma_best_is(of: Seq<Meant>, greatest: bool) -> (j: int)
    requires
        of.len() > 0,
    ensures
        0 <= j < of.len(),
        best(of, greatest) == of[j],
    decreases of.len(),
{
    if of.len() == 1 {
        0
    } else {
        let before = lemma_best_is(of.drop_last(), greatest);
        if best(of, greatest) == of.last() {
            of.len() - 1
        } else {
            before
        }
    }
}

/// What `r` says is known of the one that is picked.
pub(super) open spec fn picks_one(vals: Seq<Val>, r: Val) -> bool {
    let kind = picked(columns_of(vals), types_in(vals), 0, 1).kind;
    &&& r.kind == if kind is Time {
        Kind::Num
    } else {
        kind
    }
    &&& !r.list
    &&& r.whole_of is None
    &&& r.check.says() == one_of(types_in(vals), 0, 1)
    &&& forall|i: int, ty: Ty|
        0 <= i < vals.len() && #[trigger] has(vals[i].types, ty) ==> has(r.types, ty)
    &&& forall|i: int| #![trigger vals[i]] 0 <= i < vals.len() && vals[i].list ==> r.types.field
}

/// The value that is picked is one of the call's column.
#[verifier::spinoff_prover]
proof fn lemma_picked_told(
    vals: Seq<Val>,
    w: World,
    at: Scope,
    args: Seq<Meant>,
    greatest: bool,
    r: Val,
)
    requires
        told_vals(vals, w, at, args),
        nulls_empty(vals),
        picks_one(vals, r),
        plainly(r.term.formal()),
        worth(w, r.term, at, extreme_of(candidates(args), greatest).v),
    ensures
        told_val(r, w, at, extreme_of(candidates(args), greatest)),
        !(extreme_of(candidates(args), greatest).ty is Bool),
{
    let of = candidates(args);
    let made = extreme_of(of, greatest);
    if of.len() == 0 {
        assert(listed(made.v) =~= seq![made.v]);
    } else {
        let j = lemma_best_is(of, greatest);
        let (i, n) = lemma_from(args, j);
        let (x, a) = (vals[i], args[i]);
        assert(told_val(x, w, at, a));
        lemma_side(x, w, at, a);
        lemma_no_list(x, w, at, a);
        let found = these_of(a)[n];
        assert(best(of, greatest) == found);
        assert(!(a.v is Missing));
        assert(has(x.types, a.ty));
        assert(!(x.check is Null));
        super::chosen_said::lemma_picked_holds(vals, 0, i);
        assert(listed(a.v)[n] == found.v);
        assert(is_of(x.kind, listed(a.v)[n]));
        if let Value::List(all) = a.v {
            assert(of_a_list(all[n]));
            assert(x.list);
        } else {
            assert(plain(found.v) == side(a));
        }
        let v = made.v;
        assert(listed(v) =~= seq![v]);
        assert(one(v) == v);
    }
}

/// What is known of such a call, by what is known of its arguments.
#[verifier::spinoff_prover]
proof fn lemma_known(cols: Layout, of: Expr, name: Text, args: Seq<Expr>, vals: Seq<Val>)
    requires
        calls_it(of, name, args),
        is_extreme(name, args),
        vals.len() == args.len(),
        forall|i: int|
            #![trigger vals[i]]
            0 <= i < vals.len() ==> vals[i].kind == told_known(cols, args[i]).kind && vals[i].list
                == told_known(cols, args[i]).list && vals[i].check.says() == told_type(args[i]),
    ensures
        ({
            let kind = picked(columns_of(vals), types_in(vals), 0, 1).kind;
            told_known(cols, of) == column(
                if kind is Time {
                    Kind::Num
                } else {
                    kind
                },
                false,
            )
        }),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(crate::spl::meaning::values::typing::either_column);
    hide(call_type);
    hide(picked);
    hide(function_column);
    letters!["min" "max" "mvfilter" "mvmap" "split" "if" "case" "validate" "coalesce" "ifnull" "nullif"];
    reveal(told_known);
    reveal(told_type);
    let (columns, types) = (columns_of(vals), types_in(vals));
    let bare = args.map_values(|e: Expr| known(cols, e));
    lemma_alike_picked(bare, columns, types);
    assert forall|c: Seq<Column>, t: Seq<Checked>|
        c.len() == args.len() && t.len() == args.len() && (forall|i: int|
            0 <= i < c.len() ==> c[i] == bare[i]) && (forall|i: int|
            0 <= i < t.len() ==> t[i] == types[i]) implies #[trigger] function_column(
        name,
        c,
        t,
        args,
    ) == column(
        if picked(columns, types, 0, 1).kind is Time {
            Kind::Num
        } else {
            picked(columns, types, 0, 1).kind
        },
        false,
    ) by {
        assert(c =~= bare);
        assert(t =~= types);
        lemma_function_column(name, c, t, args);
    }
}

/// What is known of the one that is picked goes by the kinds and by which has several.
#[verifier::spinoff_prover]
proof fn lemma_alike_picked(a: Seq<Column>, b: Seq<Column>, types: Seq<Checked>)
    requires
        a.len() == b.len(),
        a.len() == types.len(),
        forall|i: int|
            #![trigger a[i]]
            #![trigger b[i]]
            0 <= i < a.len() ==> a[i].kind == b[i].kind && a[i].list == b[i].list,
    ensures
        picked(a, types, 0, 1).kind == picked(b, types, 0, 1).kind,
{
    lemma_alike_from(a, b, types, 0);
}

proof fn lemma_alike_from(a: Seq<Column>, b: Seq<Column>, types: Seq<Checked>, i: int)
    requires
        a.len() == b.len(),
        a.len() == types.len(),
        0 <= i <= a.len(),
        forall|i: int|
            #![trigger a[i]]
            #![trigger b[i]]
            0 <= i < a.len() ==> a[i].kind == b[i].kind && a[i].list == b[i].list,
    ensures
        ({
            let x = crate::spl::meaning::values::typing::one_column(a, types, i, 1);
            let y = crate::spl::meaning::values::typing::one_column(b, types, i, 1);
            (x is Some) == (y is Some) && (x is Some ==> x->0.kind == y->0.kind && x->0.list
                == y->0.list)
        }),
    decreases a.len() - i,
{
    if i < a.len() {
        lemma_alike_from(a, b, types, i + 1);
        assert(a[i].kind == b[i].kind && a[i].list == b[i].list);
    }
}

/// The column of the function.
#[verifier::spinoff_prover]
proof fn lemma_function_column(
    name: Text,
    columns: Seq<Column>,
    types: Seq<Checked>,
    args: Seq<Expr>,
)
    requires
        is_extreme(name, args),
    ensures
        function_column(name, columns, types, args) == column(
            if picked(columns, types, 0, 1).kind is Time {
                Kind::Num
            } else {
                picked(columns, types, 0, 1).kind
            },
            false,
        ),
{
    hide(picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "isbool" "isarray" "isdouble" "isjson"
        "ismv" "isobject" "json_has_key_exact" "like" "match" "cidrmatch" "searchmatch" "true"
        "false" "in" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "tonumber" "atan2" "pi" "round" "log" "min" "max"];
    letters!["len" "length" "mvcount" "bit_and" "bit_or" "bit_xor" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512"
        "tostring" "urldecode" "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim"
        "rtrim" "split" "mvzip" "mvdedup" "mvsort" "mvindex"];
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_checked(of: Expr, name: Text, args: Seq<Expr>, types: Seq<Checked>)
    requires
        calls_it(of, name, args),
        is_extreme(name, args),
        types.len() == args.len(),
        forall|i: int| #![trigger types[i]] 0 <= i < types.len() ==> types[i] == told_type(args[i]),
    ensures
        told_type(of) == one_of(types, 0, 1),
        told_condition(of) == (told_type(of) is Bool),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(one_of);
    letters!["min" "max" "if" "case" "coalesce" "ifnull"];
    reveal(told_type);
    reveal(told_condition);
    assert forall|t: Seq<Checked>|
        t.len() == types.len() && (forall|i: int|
            0 <= i < t.len() ==> t[i] == types[i]) implies #[trigger] call_type(name, t) == one_of(
        types,
        0,
        1,
    ) by {
        assert(t =~= types);
    }
}

/// None of the arguments is a condition, so the call is none.
proof fn lemma_no_condition(types: Seq<Checked>, i: int)
    requires
        0 <= i <= types.len(),
        forall|i: int| 0 <= i < types.len() ==> !((#[trigger] types[i]) is Bool),
    ensures
        !(one_of(types, i, 1) is Bool),
    decreases types.len() - i,
{
    if i < types.len() {
        lemma_no_condition(types, i + 1);
    }
}

/// `min` and `max`, by a term that is worth the best of the values.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_extreme_said(
    me: Lowering,
    table: Table,
    of: Expr,
    greatest: bool,
    args: Seq<Expr>,
    vals: Seq<Val>,
    r: Val,
)
    requires
        calls_it(
            of,
            if greatest {
                "max"@
            } else {
                "min"@
            },
            args,
        ),
        args.len() >= 1,
        vals.len() == args.len(),
        forall|i: int| 0 <= i < vals.len() ==> value_said(me, table, args[i], #[trigger] vals[i]),
        nulls_empty(vals),
        picks_one(vals, r),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Seq<Meant>| #[trigger]
            told_vals(vals, w, at, a) && are_held(a) ==> worth(
                w,
                r.term,
                at,
                extreme_of(candidates(a), greatest).v,
            ),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(settled);
    hide(given);
    hide(picks_one);
    hide(nulls_empty);
    hide(extreme_of);
    hide(are_held);
    let name = if greatest {
        "max"@
    } else {
        "min"@
    };
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        let types = types_in(vals);
        assert forall|i: int| #![trigger vals[i]] 0 <= i < vals.len() implies vals[i].kind
            == told_known(cols, args[i]).kind && vals[i].list == told_known(cols, args[i]).list
            && vals[i].check.says() == told_type(args[i]) && !told_condition(args[i]) && types[i]
            == told_type(args[i]) by {
            lemma_argument_taken(cols, of, name, args, i);
            assert(value_said(me, table, args[i], vals[i]));
        }
        assert forall|i: int| 0 <= i < types.len() implies !((#[trigger] types[i]) is Bool)
            && types[i] == told_type(args[i]) by {
            assert(vals[i].check.says() == types[i]);
            reveal(told_type);
            reveal(told_condition);
        }
        lemma_known(cols, of, name, args, vals);
        lemma_checked(of, name, args, types);
        lemma_no_condition(types, 0);
        assert(r.check.says() == one_of(types, 0, 1) && !r.list && r.kind == told_known(
            cols,
            of,
        ).kind) by {
            reveal(picks_one);
        }
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            let a = args.map_values(|e: Expr| told_made(on, e));
            assert forall|i: int| 0 <= i < vals.len() implies told_val(
                #[trigger] vals[i],
                w,
                at,
                a[i],
            ) by {
                lemma_argument_taken(cols, of, name, args, i);
                lemma_reach_part(on, of, i);
                assert(value_said(me, table, args[i], vals[i]));
            }
            lemma_reach_numbers(on, of);
            lemma_named(name, a, args);
            assert(told_vals(vals, w, at, a));
            let made = extreme_of(candidates(a), greatest);
            lemma_picked_told(vals, w, at, a, greatest, r);
            lemma_given(on, name, a, args);
            lemma_call_is(on, of, name, args);
            assert(known(on.cols, of).kind == r.kind) by {
                reveal(told_known);
            }
            lemma_held_settled(on.cols, of, made, false);
        }
    }
}

/// What the meaning says of `min` and `max`.
#[verifier::spinoff_prover]
proof fn lemma_named(name: Text, a: Seq<Meant>, args: Seq<Expr>)
    requires
        name == "min"@ || name == "max"@,
        a.len() >= 1,
    ensures
        given(name, a, args) == Some(extreme_of(candidates(a), name == "max"@)),
        super::numbers_said::numbers_reached(name, a, args) ==> are_held(a),
        super::numbers_said::is_computed(name),
        "min"@ != "max"@,
{
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max"];
}

} // verus!
