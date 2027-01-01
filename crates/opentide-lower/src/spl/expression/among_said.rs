//! What `x IN (a, b)`, `` x IN `m` `` and `x LIKE "a%"` give when their parts are what the
//! meaning says, as `said` has it of the other kinds.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::among::{is_among, told_among};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, lemma_reach_parts, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::{arg_gives, args_give, is_settled, lemma_truth_is, macro_asks};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, as_tested, asked, compare_holds, made_said, told_condition, told_covered,
    told_made, told_truth, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::held::fits;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::like_holds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{among, holds, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, boxed, macro_args, macro_name};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Called, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, argument_gives, lemma_box_gives, lemma_truth_tells, tells, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

verus! {

// ---- `IN` with values
/// A value of the list is a smaller expression.
pub(in crate::spl) proof fn lemma_item_smaller(of: Expr, i: int)
    requires
        of.says matches Says::Among(_, items) && 0 <= i < items@.len(),
    ensures
        of.says matches Says::Among(_, items) && is_smaller_than(items@[i], of),
{
    if let Says::Among(_, items) = of.says {
        assert(is_smaller_than(items@[i], items));
    }
}

/// What the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_among_is(on: On, of: Expr, tested: Expr, items: Seq<Expr>)
    requires
        of.says matches Says::Among(x, all) && *x == tested && all@ == items,
    ensures
        told_made(on, of) == (Meant {
            v: among(told_made(on, tested), items.map_values(|e: Expr| told_made(on, e))),
            ty: Ty::Bool,
        }),
{
    hide(super::super::meaning::values::macro_name);
    hide(super::super::meaning::values::macro_args);
    hide(super::super::meaning::values::unread_box);
    hide(super::super::meaning::values::read_values);
    hide(super::super::meaning::values::boxed);
    hide(super::super::meaning::values::name_made);
    hide(super::super::meaning::values::operators::compared);
    hide(super::super::meaning::values::operators::chained);
    hide(super::super::meaning::values::operators::negated);
    hide(super::super::meaning::values::element_name);
    hide(super::super::meaning::values::typing::known);
    hide(super::super::meaning::values::typing::checked);
    hide(super::super::meaning::values::settled);
    hide(super::super::meaning::values::call_made);
    hide(super::super::meaning::values::call_of);
    hide(among);
    reveal(told_made);
    assert(super::super::meaning::values::parts_made(on, of) =~= items.map_values(
        |e: Expr| told_made(on, e),
    ));
}

/// It is taken only where each of its values is.
#[verifier::spinoff_prover]
proof fn lemma_among_taken(cols: Layout, of: Expr, tested: Expr, items: Seq<Expr>)
    requires
        of.says matches Says::Among(x, all) && *x == tested && all@ == items,
        told_covered(cols, of),
    ensures
        told_condition(of),
        told_covered(cols, tested),
        forall|i: int| 0 <= i < items.len() ==> told_covered(cols, #[trigger] items[i]),
{
    reveal(told_condition);
    reveal(told_covered);
}

/// It holds where `=` does with one of the values: a value that is not there is equal to
/// none.
#[verifier::spinoff_prover]
proof fn lemma_among_holds(a: Meant, bs: Seq<Meant>)
    ensures
        holds(Meant { v: among(a, bs), ty: Ty::Bool }) == is_among(a, bs),
{
    if is_among(a, bs) {
        let j = choose|j: int| 0 <= j < bs.len() && compare_holds(Sign::Eq, a, #[trigger] bs[j]);
        assert(some(a.v));
        assert(super::super::meaning::values::operators::compared(Sign::Eq, a, bs[j])
            == Value::Bool(true));
    }
}

/// `x IN (a, b)`, by the test of its values.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_among_said(
    me: Lowering,
    table: Table,
    of: Expr,
    tested: (Expr, Val),
    items: Seq<Expr>,
    values: Seq<Val>,
    r: Predicate,
)
    requires
        of.says matches Says::Among(x, all) && *x == tested.0 && all@ == items,
        value_said(me, table, tested.0, tested.1),
        items.len() == values.len(),
        forall|i: int|
            0 <= i < items.len() ==> value_said(me, table, items[i], #[trigger] values[i]),
        forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger]
            told_among(tested.1, values, w, at, a, bs) ==> true_when(w, r, at, is_among(a, bs)),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_among_taken(cols, of, tested.0, items);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let a = told_made(on, tested.0);
            let bs = items.map_values(|e: Expr| told_made(on, e));
            lemma_among_is(on, of, tested.0, items);
            lemma_reach_parts(on, of);
            lemma_truth_is(on, of);
            assert forall|j: int| 0 <= j < bs.len() implies told_val(
                #[trigger] values[j],
                w,
                at,
                bs[j],
            ) by {
                lemma_reach_part(on, of, j);
                assert(told_covered(cols, items[j]));
                assert(value_said(me, table, items[j], values[j]));
            }
            assert(told_among(tested.1, values, w, at, a, bs));
            lemma_among_holds(a, bs);
        }
    }
}

// ---- `IN` with a macro
/// What the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_among_macro_is(on: On, of: Expr, tested: Expr, called: Called)
    requires
        of.says matches Says::AmongMacro(x, c) && *x == tested && c == called,
        !(told_made(on, tested).ty is Bool),
    ensures
        told_made(on, of) == boxed(
            on,
            macro_name(called),
            seq![side(told_made(on, tested))] + macro_args(on, called),
            true,
        ),
{
    reveal(told_made);
}

/// What the type check says of it.
#[verifier::spinoff_prover]
proof fn lemma_among_macro_taken(cols: Layout, of: Expr, tested: Expr)
    requires
        of.says matches Says::AmongMacro(x, _) && *x == tested,
    ensures
        told_condition(of),
        told_covered(cols, of) ==> told_covered(cols, tested),
{
    reveal(told_condition);
    reveal(told_covered);
}

/// What its box is given.
#[verifier::spinoff_prover]
proof fn lemma_among_macro_given(
    on: On,
    w: World,
    at: Scope,
    called: Called,
    of: Boxed,
    first: Term,
    v: Value,
)
    requires
        fits(on, w, at),
        macro_asks(called, of, seq![Argument::Of(first), Argument::Row]),
        plainly(first.formal()),
        worth(w, first, at, v),
    ensures
        args_give(w, of.args@, at, seq![v] + macro_args(on, called)),
{
    let values = seq![v] + macro_args(on, called);
    let two = seq![Argument::Of(first), Argument::Row];
    assert forall|i: int| 0 <= i < values.len() implies arg_gives(
        w,
        #[trigger] of.args@[i],
        at,
        values[i],
    ) by {
        if i < 2 {
            assert(of.args@[i] == two[i]);
        }
    }
}

/// A box as a condition holds where Splunk says so.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_box_holds(
    on: On,
    w: World,
    at: Scope,
    r: Predicate,
    of: Boxed,
    values: Seq<Value>,
)
    requires
        fits(on, w, at),
        admits(w.module, w.env),
        is_settled(of),
        args_give(w, of.args@, at, values),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && (
            x matches means::Term::Opaque(call) && box_says(of, call))),
    ensures
        true_when(w, r, at, holds(boxed(on, of.name@, values, true))),
{
    let holds = holds(boxed(on, of.name@, values, true));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let x = p->Truth_0;
        let call = x->Opaque_0;
        assert forall|i: int| 0 <= i < values.len() implies argument_gives(
            w,
            #[trigger] call.args[i],
            at,
            values[i],
        ) by {
            assert(arg_gives(w, of.args@[i], at, values[i]));
            assert(argument_says(of.args@[i], call.args[i]));
        }
        lemma_box_gives(w, call, at, values);
        lemma_truth_tells(w, x, at, answer(w.env, of.name@, values));
    }
}

/// `` x IN `m` ``, as the box of the macro.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_among_macro_said(
    me: Lowering,
    table: Table,
    of: Expr,
    tested: (Expr, Val),
    called: Called,
    first: Term,
    asks: Boxed,
    r: Predicate,
)
    requires
        of.says matches Says::AmongMacro(x, c) && *x == tested.0 && c == called,
        value_said(me, table, tested.0, tested.1),
        plainly(tested.1.term.formal()) ==> plainly(first.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, tested.1.term, at, v) ==> worth(w, first, at, as_tested(tested.1.kind, v)),
        macro_asks(called, asks, seq![Argument::Of(first), Argument::Row]),
        is_settled(asks),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && (
            x matches means::Term::Opaque(call) && box_says(asks, call))),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    let cols = table.layout(me.elements());
    lemma_among_macro_taken(cols, of, tested.0);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let a = told_made(on, tested.0);
            lemma_reach_parts(on, of);
            assert(told_val(tested.1, w, at, a));
            lemma_among_macro_is(on, of, tested.0, called);
            lemma_truth_is(on, of);
            lemma_side(tested.1, w, at, a);
            lemma_among_macro_given(on, w, at, called, asks, first, side(a));
            lemma_box_holds(on, w, at, r, asks, seq![side(a)] + macro_args(on, called));
        }
    }
}

// ---- `LIKE`
/// `like` is looked up among the conditions.
#[verifier::spinoff_prover]
proof fn lemma_like_is_no_text()
    ensures
        !super::super::meaning::calls::texts::is_one("like"@),
{
    reveal_strlit("len");
    reveal_strlit("length");
    reveal_strlit("like");
    reveal_strlit("lower");
    reveal_strlit("ltrim");
    reveal_strlit("md5");
    reveal_strlit("replace");
    reveal_strlit("rtrim");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    reveal_strlit("substr");
    reveal_strlit("tostring");
    reveal_strlit("trim");
    reveal_strlit("upper");
    reveal_strlit("urldecode");
}

#[verifier::spinoff_prover]
proof fn lemma_like_is_no_list()
    ensures
        !super::super::meaning::calls::lists::is_one("like"@),
{
    reveal_strlit("like");
    reveal_strlit("mvappend");
    reveal_strlit("mvcount");
    reveal_strlit("mvdedup");
    reveal_strlit("mvfind");
    reveal_strlit("mvindex");
    reveal_strlit("mvjoin");
    reveal_strlit("mvsort");
    reveal_strlit("mvzip");
    reveal_strlit("split");
}

/// What a condition of that name gives.
#[verifier::spinoff_prover]
proof fn lemma_like_gives(args: Seq<Meant>, written: Seq<Expr>, pattern: Seq<char>)
    requires
        args.len() == 2,
        super::super::meaning::values::written_text(written[1]) == Some(pattern),
    ensures
        super::super::meaning::calls::conditions::given("like"@, args, written) == Some(
            like_holds(args[0], pattern),
        ),
{
    hide(like_holds);
    hide(super::super::meaning::calls::conditions::is_number);
    hide(super::super::meaning::calls::conditions::is_string);
    hide(super::super::meaning::calls::conditions::is_whole);
    hide(super::super::meaning::calls::conditions::matched);
    hide(super::super::meaning::calls::conditions::in_net);
    reveal_strlit("isint");
    reveal_strlit("isnum");
    reveal_strlit("isstr");
    reveal_strlit("like");
    reveal_strlit("match");
}

#[verifier::spinoff_prover]
proof fn lemma_like_is_given(on: On, a: Meant, b: Meant, x: Expr, y: Expr, pattern: Seq<char>)
    requires
        super::super::meaning::values::written_text(y) == Some(pattern),
    ensures
        super::super::meaning::calls::given(on, "like"@, seq![a, b], seq![x, y]) == Some(
            like_holds(a, pattern),
        ),
{
    hide(like_holds);
    hide(super::super::meaning::calls::texts::is_one);
    hide(super::super::meaning::calls::lists::is_one);
    hide(super::super::meaning::calls::texts::given);
    hide(super::super::meaning::calls::lists::given);
    hide(super::super::meaning::calls::conditions::given);
    reveal(super::super::meaning::calls::given);
    lemma_like_is_no_text();
    lemma_like_is_no_list();
    assert(super::super::meaning::calls::conditions::is_one("like"@));
    lemma_like_gives(seq![a, b], seq![x, y], pattern);
}

/// What the meaning says of it, with a pattern that is written.
#[verifier::spinoff_prover]
proof fn lemma_like_is(on: On, of: Expr, tested: Expr, pattern: Seq<char>)
    requires
        of.says matches Says::Like(x, y) && *x == tested && (y.says matches Says::Text(p) && p@
            == pattern),
    ensures
        told_made(on, of) == like_holds(told_made(on, tested), pattern),
        told_made(on, of).ty is Bool,
{
    hide(super::super::meaning::values::macro_name);
    hide(super::super::meaning::values::macro_args);
    hide(super::super::meaning::values::unread_box);
    hide(super::super::meaning::values::read_values);
    hide(super::super::meaning::values::boxed);
    hide(super::super::meaning::values::name_made);
    hide(super::super::meaning::values::operators::compared);
    hide(super::super::meaning::values::operators::chained);
    hide(super::super::meaning::values::operators::negated);
    hide(super::super::meaning::values::element_name);
    hide(super::super::meaning::values::typing::known);
    hide(super::super::meaning::values::typing::checked);
    hide(super::super::meaning::values::settled);
    hide(super::super::meaning::values::call_made);
    hide(super::super::meaning::values::call_of);
    hide(like_holds);
    reveal(told_made);
    if let Says::Like(x, y) = of.says {
        lemma_like_is_given(on, told_made(on, *x), told_made(on, *y), *x, *y, pattern);
    }
    assert(like_holds(told_made(on, tested), pattern).ty is Bool) by {
        reveal(like_holds);
    }
}

/// What the type check says of it.
#[verifier::spinoff_prover]
proof fn lemma_like_taken(cols: Layout, of: Expr, tested: Expr)
    requires
        of.says matches Says::Like(x, _) && *x == tested,
    ensures
        told_condition(of),
        told_covered(cols, of) ==> told_covered(cols, tested),
{
    reveal(told_condition);
    reveal(told_covered);
}

/// `x LIKE "a%"`, by the test of its value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_like_said(
    me: Lowering,
    table: Table,
    of: Expr,
    tested: (Expr, Val),
    pattern: Seq<char>,
    r: Predicate,
)
    requires
        of.says matches Says::Like(x, y) && *x == tested.0 && (y.says matches Says::Text(p) && p@
            == pattern),
        value_said(me, table, tested.0, tested.1),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(tested.1, w, at, a) ==> true_when(w, r, at, holds(like_holds(a, pattern))),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    let cols = table.layout(me.elements());
    lemma_like_taken(cols, of, tested.0);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let a = told_made(on, tested.0);
            lemma_reach_parts(on, of);
            assert(told_val(tested.1, w, at, a));
            lemma_like_is(on, of, tested.0, pattern);
            lemma_truth_is(on, of);
        }
    }
}

} // verus!
