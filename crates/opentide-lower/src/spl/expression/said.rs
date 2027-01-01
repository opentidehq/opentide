//! What each kind of expression gives when its parts are what the meaning says: one lemma
//! for what the meaning says of the kind, and one that puts the parts together.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::points::has_no_infinite;
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_parts, negates, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::{of_a_list, told_both, typed};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Val, asked, held_by, made_said, told_condition, told_covered, told_known, told_made,
    told_truth, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use super::{
    Meant, answers_no_span, as_splunk_holds, as_tested, checked, compare_holds, fields_as_splunk,
    known, meant, no_span, refused, test_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, dressed, lemma_dressed, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::held::{fits, is_flat};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::known::{as_a_field, lemma_answer_held, lemma_field_held};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{compared, holds, negated};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{answers_as_splunk, column, elements_held};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{
    Ty, boxed, macro_args, macro_name, name_made, read_values, truth, unread_box,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{
    Layout, On, can_hold, field, is_of, known_of, place_of, plain, read, whole_row,
};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Called, Expr, Read, Says, Sign};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::spl::times::lemma_dressed_worth;
#[cfg(verus_keep_ghost)]
use crate::tested::{How, against, asking, beside, decided, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, argument_gives, gives, lemma_box_gives, lemma_settled_gives, lemma_truth_tells, tells,
    true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::stands_for;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column as column_at, listed, one as alone};
use vstd::prelude::*;

verus! {

// ---- What stays, and what is dressed
/// A value at its place in the query is what it was.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_value_at(me: Lowering, table: Table, of: Expr, bare: Val, r: Val)
    requires
        value_said(me, table, of, bare),
        dressed(r.term.formal(), bare.term.formal()),
        !plainly(bare.term.formal()) || plainly(r.term.formal()),
        r.kind == bare.kind,
        r.list == bare.list,
        r.types == bare.types,
        r.check == bare.check,
        r.whole_of == bare.whole_of,
    ensures
        value_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_dressed_worth(w, r.term, bare.term, at, told_made(on, of).v);
        }
    }
}

/// What is said of a value by what it is asked of is said by what stays but for what is
/// left out.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_value_said_stays(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: Expr,
    r: Val,
)
    requires
        me.stays_but_aside(was),
        value_said(me, table, of, r),
    ensures
        value_said(was, table, of, r),
{
    let cols = table.layout(was.elements());
    me.lemma_aside_elements(was);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(was, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            me.lemma_aside_fits(was, table, on, w, at);
            assert(asked(me, table, on, w, at));
        }
    }
}

// ---- What is written
/// A number the search writes: what it gives.
#[verifier::spinoff_prover]
proof fn lemma_number_made(on: On, of: Expr, text: Seq<char>)
    requires
        of.says matches Says::Number(t) && t@ == text,
    ensures
        told_made(on, of) == (Meant {
            v: match read_number(text) {
                Some(n) => n,
                None => Value::Missing,
            },
            ty: Ty::Num,
        }),
{
    reveal(told_made);
}

/// A number the search writes: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_number_known(cols: Layout, of: Expr)
    requires
        of.says matches Says::Number(_),
    ensures
        told_known(cols, of) == column(Kind::Num, false),
        told_type(of) is Num,
        !told_condition(of),
{
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// A number the search writes, as the term of its value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_number_said(
    me: Lowering,
    table: Table,
    of: Expr,
    text: Seq<char>,
    r: Val,
)
    requires
        of.says matches Says::Number(t) && t@ == text,
        r.kind is Num,
        !r.list,
        r.types.num,
        r.check is Num,
        r.whole_of matches Some(n) ==> read_number(text) == Some(Value::Int(n as int)),
        plainly(r.term.formal()),
        read_number(text) matches Some(v) && (v is Int || v is Real) && forall|w: World, at: Scope|
         #[trigger]
            worth(w, r.term, at, v),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_number_known(cols, of);
    let v = read_number(text)->0;
    assert(listed(v) == seq![v]);
    assert(held_by(Kind::Num, false, v));
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_number_made(on, of, text);
        assert(worth(w, r.term, at, v));
    }
}

/// A text the search writes: what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_text_made(on: On, of: Expr, text: Seq<char>)
    requires
        of.says matches Says::Text(t) && t@ == text,
    ensures
        told_made(on, of) == (Meant { v: Value::Str(text), ty: Ty::Str }),
{
    reveal(told_made);
}

/// A text the search writes: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_text_known(on: On, of: Expr, text: Seq<char>)
    requires
        of.says matches Says::Text(t) && t@ == text,
    ensures
        told_known(on.cols, of) == column(Kind::Str, false),
        told_type(of) is Str,
        !told_condition(of),
{
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// A text the search writes: what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_text_is(on: On, of: Expr, text: Seq<char>)
    requires
        of.says matches Says::Text(t) && t@ == text,
    ensures
        told_made(on, of) == (Meant { v: Value::Str(text), ty: Ty::Str }),
        told_known(on.cols, of) == column(Kind::Str, false),
        told_type(of) is Str,
        !told_condition(of),
{
    lemma_text_made(on, of, text);
    lemma_text_known(on, of, text);
}

/// A text the search writes, as the term of it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_text_said(
    me: Lowering,
    table: Table,
    of: Expr,
    text: Seq<char>,
    r: Val,
)
    requires
        of.says matches Says::Text(t) && t@ == text,
        r.kind is Str,
        !r.list,
        r.types.text,
        r.check is Str,
        r.whole_of is None,
        plainly(r.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Str(text)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_text_is(any_on(cols), of, text);
    let v = Value::Str(text);
    assert(listed(v) == seq![v]);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_text_is(on, of, text);
        assert(worth(w, r.term, at, v));
    }
}

/// Something that is asked of these columns.
spec fn any_on(cols: Layout) -> On {
    On { cols, ..arbitrary() }
}

/// A name in quotes, or one with no point: what it gives.
#[verifier::spinoff_prover]
proof fn lemma_field_made(on: On, of: Expr, name: Seq<char>)
    requires
        names(of, name),
    ensures
        told_made(on, of) == (Meant { v: field(on, name), ty: Ty::Field }),
{
    reveal(told_made);
}

/// A name in quotes, or one with no point: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_field_known(on: On, of: Expr, name: Seq<char>)
    requires
        names(of, name),
    ensures
        told_known(on.cols, of) == column(
            known_of(on.cols, name).kind,
            known_of(on.cols, name).list,
        ),
        told_type(of) is Field,
        !told_condition(of),
{
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// A name in quotes, or one with no point: what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_field_is(on: On, of: Expr, name: Seq<char>)
    requires
        names(of, name),
    ensures
        told_made(on, of) == (Meant { v: field(on, name), ty: Ty::Field }),
        told_known(on.cols, of) == column(
            known_of(on.cols, name).kind,
            known_of(on.cols, name).list,
        ),
        told_type(of) is Field,
        !told_condition(of),
{
    lemma_field_made(on, of, name);
    lemma_field_known(on, of, name);
}

/// Whether an expression is one field, by its name.
pub(in crate::spl) open spec fn names(of: Expr, name: Seq<char>) -> bool {
    match of.says {
        Says::Field(n) => n@ == name,
        Says::Name(n) => n@ == name && !name.contains('.'),
        _ => false,
    }
}

/// A field, as the term of what it holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_field_said(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    r: Val,
)
    requires
        names(of, name),
        r.types.field,
        r.check is Field,
        r.whole_of is None,
        plainly(r.term.formal()),
        r.kind == known_of(table.layout(me.elements()), name).kind,
        r.list == known_of(table.layout(me.elements()), name).list,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(w, r.term, at, field(on, name)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_field_is(any_on(cols), of, name);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_field_is(on, of, name);
        lemma_field_held(on, name);
        let v = field(on, name);
        assert(can_hold(known_of(on.cols, name), v));
        lemma_one_of_one(on, name);
        lemma_field_typed(on, w, at, name);
    }
}

/// A name with points is the text that its parts put together are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_points_said(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    r: Val,
)
    requires
        of.says matches Says::Name(n) && n@ == name,
        name.contains('.'),
        r.kind is Str && !r.list && r.check is Str,
        has_no_infinite(name) ==> forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) ==> told_val(r, w, at, name_made(on, name)) && name_made(
                on,
                name,
            ).ty is Str,
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    reveal(told_covered);
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
    reveal(told_made);
}

/// The value of a field is what the meaning has.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_field_told(
    me: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    name: Seq<char>,
    r: Val,
)
    requires
        asked(me, table, on, w, at),
        r.types.field,
        r.whole_of is None,
        plainly(r.term.formal()),
        r.kind == known_of(table.layout(me.elements()), name).kind,
        r.list == known_of(table.layout(me.elements()), name).list,
        worth(w, r.term, at, field(on, name)),
    ensures
        told_val(r, w, at, Meant { v: field(on, name), ty: Ty::Field }),
{
    lemma_field_held(on, name);
    let v = field(on, name);
    assert(can_hold(known_of(on.cols, name), v));
    lemma_one_of_one(on, name);
    lemma_field_typed(on, w, at, name);
}

/// What a field holds has the shape of a field's value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_field_typed(on: On, w: World, at: Scope, name: Seq<char>)
    requires
        fits(on, w, at),
        answers_as_splunk(on.env),
        fields_as_splunk(on),
    ensures
        typed(Meant { v: field(on, name), ty: Ty::Field }),
{
    let v = field(on, name);
    assert(as_splunk_holds(v));
    lemma_field_held(on, name);
    if on.cols.elements.contains_key(name) {
        assert(alone(on.held[on.cols.elements[name]]) == v);
    } else {
        let held = read(on, place_of(on.cols, name));
        assert(is_flat(held));
        opentide_semantics::value::lemma_one_is_settled(
            column_at(Value::Map(on.row), place_of(on.cols, name)),
        );
        assert(alone(held) == held);
        assert(v == alone(held));
        if let Value::List(items) = held {
            if items.len() == 1 {
                assert(listed(held)[0] == items[0]);
                assert(alone(items[0]) == items[0]);
            }
        } else {
            assert(listed(held)[0] == held);
        }
        if let Value::List(items) = v {
            assert(held == v);
            assert forall|i: int| 0 <= i < items.len() implies of_a_list(#[trigger] items[i]) by {
                assert(listed(held)[i] == items[i]);
                assert(is_of(known_of(on.cols, name).kind, listed(v)[i]));
            }
        }
    }
}

/// What a field holds is never a list of one value.
#[verifier::spinoff_prover]
proof fn lemma_one_of_one(on: On, name: Seq<char>)
    requires
        elements_held(on),
    ensures
        alone(field(on, name)) == field(on, name),
{
    let held = if on.cols.elements.contains_key(name) {
        on.held[on.cols.elements[name]]
    } else {
        opentide_semantics::value::column(Value::Map(on.row), place_of(on.cols, name))
    };
    lemma_alone_twice(held);
}

/// One value of one value is that value.
proof fn lemma_alone_twice(v: Value)
    ensures
        alone(alone(v)) == alone(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_alone_twice(items[0]);
        }
    }
}

// ---- The signs
/// `+a`: what `a` is.
#[verifier::spinoff_prover]
proof fn lemma_plus_is(of: Expr, a: Expr)
    requires
        of.says matches Says::Plus(x) && *x == a,
    ensures
        forall|on: On| #[trigger] told_made(on, of) == told_made(on, a),
        forall|on: On| #[trigger] told_truth(on, of) == told_truth(on, a),
        forall|cols: Layout| #[trigger] told_known(cols, of) == told_known(cols, a),
        forall|cols: Layout| #[trigger] told_covered(cols, of) == told_covered(cols, a),
        told_condition(of) == told_condition(a),
        told_type(of) == told_type(a),
{
    reveal(told_made);
    reveal(told_truth);
    reveal(told_known);
    reveal(told_covered);
    reveal(told_condition);
    reveal(told_type);
}

/// `+a` is said of what is said of `a`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_plus_said(me: Lowering, table: Table, of: Expr, a: Expr, r: Made)
    requires
        of.says matches Says::Plus(x) && *x == a,
        made_said(me, table, a, r),
    ensures
        made_said(me, table, of, r),
{
    lemma_plus_is(of, a);
    let cols = table.layout(me.elements());
    assert(told_known(cols, of) == told_known(cols, a));
    assert(told_covered(cols, of) == told_covered(cols, a));
    match r {
        Made::Value(v) => {
            assert forall|on: On, w: World, at: Scope| #[trigger]
                asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
                    cols,
                    of,
                ) implies told_val(v, w, at, told_made(on, of)) && !(told_made(
                on,
                of,
            ).ty is Bool) by {
                lemma_reach_parts(on, of);
                assert(told_made(on, of) == told_made(on, a));
            }
        },
        Made::Test(t) => {
            assert forall|on: On, w: World, at: Scope| #[trigger]
                asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
                    cols,
                    of,
                ) implies true_when(w, t, at, told_truth(on, of)) && told_made(
                on,
                of,
            ).ty is Bool by {
                lemma_reach_parts(on, of);
                assert(told_made(on, of) == told_made(on, a));
                assert(told_truth(on, of) == told_truth(on, a));
            }
        },
    }
}

/// `-a`: what it gives.
#[verifier::spinoff_prover]
proof fn lemma_minus_made(on: On, of: Expr, a: Expr)
    requires
        of.says matches Says::Minus(x) && *x == a,
    ensures
        told_made(on, of) == negated(told_made(on, a)),
{
    reveal(told_made);
}

/// `-a`: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_minus_known(cols: Layout, of: Expr, a: Expr)
    requires
        of.says matches Says::Minus(x) && *x == a,
    ensures
        told_known(cols, of) == column(Kind::Num, false),
        told_type(of) is Num,
        !told_condition(of),
        told_covered(cols, of) ==> told_covered(cols, a) && !told_condition(a),
{
    reveal(told_known);
    reveal(told_covered);
    reveal(told_condition);
    reveal(told_type);
}

/// `-a` is a value that is what `negated` gives of each value `a` may be.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_minus_said(
    me: Lowering,
    table: Table,
    of: Expr,
    a: Expr,
    part: Val,
    r: Val,
)
    requires
        of.says matches Says::Minus(x) && *x == a,
        value_said(me, table, a, part),
        r.kind is Num,
        !r.list,
        r.check is Num,
        forall|w: World, at: Scope, m: Meant| #[trigger]
            told_val(part, w, at, m) && negates(m) ==> told_val(r, w, at, negated(m)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_minus_known(cols, of, a);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_minus_made(on, of, a);
            lemma_reach_parts(on, of);
            assert(told_val(part, w, at, told_made(on, a)));
        }
    }
}

// ---- Boxes
/// Whether each argument of a box is given this.
pub(in crate::spl) open spec fn args_give(
    w: World,
    args: Seq<Argument>,
    at: Scope,
    values: Seq<Value>,
) -> bool {
    &&& args.len() == values.len()
    &&& forall|i: int| 0 <= i < args.len() ==> arg_gives(w, #[trigger] args[i], at, values[i])
}

/// Whether an argument is given this: the row as a box has it, or what a term is worth.
pub(in crate::spl) open spec fn arg_gives(w: World, of: Argument, at: Scope, v: Value) -> bool {
    match of {
        Argument::Row => v == Value::Map(visible(at.row)),
        Argument::Of(t) => plainly(t.formal()) && worth(w, t, at, v),
        Argument::Named(..) => false,
    }
}

/// What the box of a part is given: the values it reads, or with more than 200 the row.
pub(in crate::spl) open spec fn read_args(on: On, reads: Seq<Read>) -> Seq<Value> {
    let args = read_values(on, reads, reads.len());
    if args.len() > 200 {
        seq![whole_row(on)]
    } else {
        args
    }
}

/// One argument more.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_one_more_arg(
    w: World,
    args: Seq<Argument>,
    at: Scope,
    values: Seq<Value>,
    term: Term,
    v: Value,
)
    requires
        args_give(w, args, at, values),
        plainly(term.formal()),
        worth(w, term, at, v),
    ensures
        args_give(w, args.push(Argument::Of(term)), at, values.push(v)),
{
    let (all, given) = (args.push(Argument::Of(term)), values.push(v));
    assert forall|i: int| 0 <= i < all.len() implies arg_gives(
        w,
        #[trigger] all[i],
        at,
        given[i],
    ) by {
        if i < args.len() {
            assert(all[i] == args[i]);
        }
    }
}

/// Whether a box is one that only its arguments decide, the same every time.
pub(in crate::spl) open spec fn is_settled(of: Boxed) -> bool {
    &&& of.reads == Some(crate::words::Depends::Args)
    &&& of.same_answer == Some(crate::words::Repeats::Always)
    &&& of.on_failure == Some(crate::words::OnFailure::Missing)
}

/// Such a box is worth what Splunk answers.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_box_worth(
    w: World,
    at: Scope,
    r: Term,
    of: Boxed,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        is_settled(of),
        args_give(w, of.args@, at, values),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
    ensures
        worth(w, r, at, answer(w.env, of.name@, values)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        answer(w.env, of.name@, values),
    ) by {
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
    }
}

/// What Splunk answers is one value, or several that are no times.
#[verifier::spinoff_prover]
proof fn lemma_answer_is(e: Env, name: Seq<char>, args: Seq<Value>)
    requires
        answers_as_splunk(e),
        answers_no_span(e),
    ensures
        held_by(Kind::Text, true, answer(e, name, args)),
        typed(Meant { v: answer(e, name, args), ty: Ty::Field }),
{
    let v = answer(e, name, args);
    lemma_answer_held(e, name, args);
    if !(v is Missing) {
        let call = means::Opaque {
            name,
            args: Seq::empty(),
            reads: crate::words::Depends::Args,
            repeats: crate::words::Repeats::Always,
            on_failure: Some(crate::words::OnFailure::Missing),
            holds: None,
        };
        let site = opentide_semantics::env::Site {
            run: opentide_semantics::env::RunId::Nth(0),
            way: Seq::empty(),
        };
        let ask = opentide_semantics::env::Ask { call, args, inputs: Seq::empty(), site };
        assert((e.boxes)(ask) is Gives);
        assert(as_a_field(v));
        assert(no_span(v));
        if let Value::List(items) = v {
            assert forall|i: int| 0 <= i < items.len() implies of_a_list(#[trigger] items[i]) by {
                assert(listed(v)[i] == items[i]);
            }
        } else {
            assert(listed(v)[0] == v);
        }
    }
}

/// A box as a value: what the meaning's `boxed` says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_box_value(
    on: On,
    w: World,
    at: Scope,
    r: Val,
    of: Boxed,
    values: Seq<Value>,
)
    requires
        fits(on, w, at),
        answers_as_splunk(on.env),
        answers_no_span(on.env),
        is_settled(of),
        args_give(w, of.args@, at, values),
        plainly(r.term.formal()),
        r.kind is Text && r.list && r.types.field && r.whole_of is None,
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
    ensures
        told_val(r, w, at, boxed(on, of.name@, values, false)),
{
    lemma_box_worth(w, at, r.term, of, values);
    lemma_answer_is(on.env, of.name@, values);
}

/// A field as Splunk has it is worth its value, a time as its seconds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_field_plain(
    me: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    name: Seq<char>,
    of: Val,
)
    requires
        asked(me, table, on, w, at),
        of.kind == known_of(table.layout(me.elements()), name).kind,
        of.list == known_of(table.layout(me.elements()), name).list,
    ensures
        as_tested(of.kind, field(on, name)) == plain(field(on, name)),
{
    lemma_field_held(on, name);
    lemma_plain_is(of.kind, of.list, field(on, name));
}

/// What a value of a kind is tested as is what Splunk has.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_plain_is(kind: Kind, list: bool, v: Value)
    requires
        can_hold(column(kind, list), v) || can_hold(Column { kind, list, evaluated: false }, v),
    ensures
        as_tested(kind, v) == plain(v),
{
    if !(v is List) {
        assert(listed(v) == seq![v]);
        assert(alone(v) == v);
        if !(v is Missing) {
            assert(is_of(kind, listed(v)[0]));
        }
    }
}

/// `` `m` ``, a macro nobody gave: what it gives.
#[verifier::spinoff_prover]
proof fn lemma_macro_made(on: On, of: Expr, called: Called)
    requires
        of.says matches Says::Macro(c) && c == called,
    ensures
        told_made(on, of) == boxed(on, macro_name(called), macro_args(on, called), false),
{
    reveal(told_made);
}

/// `` `m` ``, a macro nobody gave: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_macro_known(on: On, of: Expr, called: Called)
    requires
        of.says matches Says::Macro(c) && c == called,
    ensures
        told_known(on.cols, of) == column(Kind::Text, true),
        told_type(of) is Any,
        !told_condition(of),
{
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// `` `m` ``, a macro nobody gave: what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_macro_is(on: On, of: Expr, called: Called)
    requires
        of.says matches Says::Macro(c) && c == called,
    ensures
        told_made(on, of) == boxed(on, macro_name(called), macro_args(on, called), false),
        told_known(on.cols, of) == column(Kind::Text, true),
        told_type(of) is Any,
        !told_condition(of),
{
    lemma_macro_made(on, of, called);
    lemma_macro_known(on, of, called);
}

/// What the box of a macro is given.
#[verifier::spinoff_prover]
proof fn lemma_macro_given(on: On, w: World, at: Scope, called: Called, of: Boxed)
    requires
        fits(on, w, at),
        macro_asks(called, of, seq![Argument::Row]),
    ensures
        args_give(w, of.args@, at, macro_args(on, called)),
{
    let values = macro_args(on, called);
    assert forall|i: int| 0 <= i < values.len() implies arg_gives(
        w,
        #[trigger] of.args@[i],
        at,
        values[i],
    ) by {
        if i == 0 {
            assert(of.args@[0] == seq![Argument::Row][0]);
        }
    }
}

/// What [`super::macro_box`] ensures of its box.
pub(in crate::spl) open spec fn macro_asks(
    called: Called,
    of: Boxed,
    first: Seq<Argument>,
) -> bool {
    &&& of.name@ == macro_name(called)
    &&& of.args@.len() == first.len() + if called.given is Some {
        1int
    } else {
        0int
    }
    &&& forall|k: int| 0 <= k < first.len() ==> #[trigger] of.args@[k] == first[k]
    &&& called.given matches Some(given) ==> (of.args@.last() matches Argument::Of(t) && plainly(
        t.formal(),
    ) && forall|w: World, s: Scope| #[trigger] worth(w, t, s, Value::Str(given@)))
}

/// A macro nobody gave, as its box.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_macro_said(
    me: Lowering,
    table: Table,
    of: Expr,
    called: Called,
    asks: Boxed,
    r: Val,
)
    requires
        of.says matches Says::Macro(c) && c == called,
        macro_asks(called, asks, seq![Argument::Row]),
        is_settled(asks),
        plainly(r.term.formal()),
        r.kind is Text && r.list && r.types.field && r.whole_of is None && r.check is Any,
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                asks,
                call,
            )),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_macro_is(any_on(cols), of, called);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_macro_is(on, of, called);
        lemma_macro_given(on, w, at, called, asks);
        lemma_box_value(on, w, at, r, asks, macro_args(on, called));
    }
}

/// A part that no module says: what it gives.
#[verifier::spinoff_prover]
proof fn lemma_unread_made(on: On, of: Expr, name: Seq<char>, reads: Seq<Read>)
    requires
        of.says matches Says::Unread(n, parts) && n@ == name && parts@ == reads,
    ensures
        told_made(on, of) == unread_box(on, name, reads),
{
    reveal(told_made);
}

/// A part that no module says: what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_unread_known(on: On, of: Expr, name: Seq<char>, reads: Seq<Read>)
    requires
        of.says matches Says::Unread(n, parts) && n@ == name && parts@ == reads,
    ensures
        told_known(on.cols, of) == column(Kind::Text, true),
        told_type(of) is Any,
        !told_condition(of),
{
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// A part that no module says: what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_unread_is(on: On, of: Expr, name: Seq<char>, reads: Seq<Read>)
    requires
        of.says matches Says::Unread(n, parts) && n@ == name && parts@ == reads,
    ensures
        told_made(on, of) == unread_box(on, name, reads),
        told_known(on.cols, of) == column(Kind::Text, true),
        told_type(of) is Any,
        !told_condition(of),
{
    lemma_unread_made(on, of, name, reads);
    lemma_unread_known(on, of, name, reads);
}

/// A part that no module says, as its box.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_unread_said(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    reads: Seq<Read>,
    r: Val,
)
    requires
        of.says matches Says::Unread(n, parts) && n@ == name && parts@ == reads,
        r.kind is Text && r.list && r.check is Any,
        forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) ==> told_val(r, w, at, unread_box(on, name, reads)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_unread_is(any_on(cols), of, name, reads);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_unread_is(on, of, name, reads);
    }
}

// ---- Conditions
/// What is no connective, as a condition: a condition as it is told, and a value as the
/// truth of it, which a condition that is a value has.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_truth_said(
    me: Lowering,
    table: Table,
    of: Expr,
    part: Val,
    term: Term,
    r: Predicate,
)
    requires
        made_said(me, table, of, Made::Value(part)),
        dressed(term.formal(), part.term.formal()),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                term.formal(),
                x,
            )),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) by {
            let m = told_made(on, of);
            assert(told_val(part, w, at, m));
            lemma_dressed_worth(w, term, part.term, at, m.v);
            assert(told_truth(on, of) == (m.v == Value::Bool(true))) by {
                reveal(told_truth);
                reveal(told_made);
            }
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                told_truth(on, of),
            ) by {
                lemma_truth_tells(w, p->Truth_0, at, m.v);
            }
        }
    }
}

/// `a XOR b`: one of the two holds, and not both.
#[verifier::spinoff_prover]
proof fn lemma_xor_is(on: On, cols: Layout, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Xor(x, y) && *x == a && *y == b,
    ensures
        told_truth(on, of) == (told_truth(on, a) != told_truth(on, b)),
        told_covered(cols, of) ==> told_covered(cols, a) && told_covered(cols, b),
{
    reveal(told_truth);
    reveal(told_covered);
}

/// A condition as `true` or `false`: the value of its settled answer.
pub(in crate::spl) open spec fn as_value(r: Term, of: Predicate) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && (
        *q matches means::Predicate::Settle(p) && says(of.formal(), *p)))
}

/// It is worth whether the condition holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_as_value(w: World, r: Term, of: Predicate, at: Scope, is: bool)
    requires
        as_value(r, of),
        true_when(w, of, at, is),
    ensures
        worth(w, r, at, Value::Bool(is)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Bool(is),
    ) by {
        let p = *(*x->Bool_0)->Settle_0;
        lemma_settled_gives(w, p, at, is);
    }
}

/// How `a XOR b` compares the two.
pub(in crate::spl) open spec fn differ() -> How {
    How {
        all: false,
        every: None,
        converted: None,
        negated: true,
        missing: crate::words::Truth::False,
    }
}

/// Two conditions as values differ where one holds and the other does not.
#[verifier::spinoff_prover]
proof fn lemma_differ(
    e: opentide_semantics::env::Env,
    own: Map<Seq<char>, Seq<char>>,
    case: crate::words::Case,
    x: bool,
    y: bool,
)
    ensures
        passes(e, own, means::Op::Eq, case, differ(), Value::Bool(x), seq![Value::Bool(y)]) == (x
            != y),
{
    let values = seq![Value::Bool(y)];
    assert(values.map_values(|v: Value| stands_for(v)) =~= seq![values]);
    assert(against(values) =~= values) by {
        reveal_with_fuel(Seq::flatten, 3);
    }
    assert(listed(Value::Bool(x)) =~= seq![Value::Bool(x)]);
    assert(listed(alone(Value::Bool(x)))[0] == Value::Bool(x));
    assert(values[0] == Value::Bool(y));
    assert(decided(e, own, means::Op::Eq, case, None, Value::Bool(x), Value::Bool(y), false) == (x
        != y));
    let how = differ();
    if x != y {
        assert(decided(e, own, means::Op::Eq, case, None, Value::Bool(x), values[0], false));
    }
}

/// `a XOR b`, by the test that the two settled answers differ.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_xor_said(
    me: Lowering,
    table: Table,
    of: Expr,
    parts: (Expr, Expr),
    made: (Predicate, Predicate),
    terms: (Term, Term),
    r: Predicate,
)
    requires
        of.says matches Says::Xor(x, y) && *x == parts.0 && *y == parts.1,
        test_said(me, table, parts.0, made.0),
        test_said(me, table, parts.1, made.1),
        as_value(terms.0, made.0),
        as_value(terms.1, made.1),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> made_so(p, terms.0, Op::Eq(None), seq![terms.1], differ()),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) by {
            lemma_xor_is(on, cols, of, parts.0, parts.1);
            lemma_reach_parts(on, of);
            let (x, y) = (told_truth(on, parts.0), told_truth(on, parts.1));
            assert(true_when(w, made.0, at, x));
            assert(true_when(w, made.1, at, y));
            lemma_as_value(w, terms.0, made.0, at, x);
            lemma_as_value(w, terms.1, made.1, at, y);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                told_truth(on, of),
            ) by {
                lemma_made_so_tells(
                    w,
                    p,
                    terms.0,
                    Op::Eq(None),
                    seq![terms.1],
                    differ(),
                    at,
                    Value::Bool(x),
                    seq![Value::Bool(y)],
                );
                lemma_differ(
                    w.env,
                    w.module.tokenizers,
                    opentide_semantics::env::taken(w.env, p->Test_0.case),
                    x,
                    y,
                );
            }
        }
    }
}

// ---- Comparisons
/// What a comparison gives.
#[verifier::spinoff_prover]
proof fn lemma_compare_made(on: On, of: Expr, sign: Sign, a: Expr, b: Expr)
    requires
        of.says matches Says::Compare(s, _, x, y) && s == sign && *x == a && *y == b,
    ensures
        told_made(on, of) == (Meant {
            v: compared(sign, told_made(on, a), told_made(on, b)),
            ty: Ty::Bool,
        }),
{
    reveal(told_made);
}

/// Splunk's check finds a condition in a comparison.
#[verifier::spinoff_prover]
proof fn lemma_compare_type(cols: Layout, of: Expr, sign: Sign, a: Expr, b: Expr)
    requires
        of.says matches Says::Compare(s, _, x, y) && s == sign && *x == a && *y == b,
    ensures
        told_condition(of),
{
    reveal(told_condition);
    reveal(told_type);
}

/// It takes a comparison only where it takes both sides.
#[verifier::spinoff_prover]
proof fn lemma_compare_taken(cols: Layout, of: Expr, sign: Sign, a: Expr, b: Expr)
    requires
        of.says matches Says::Compare(s, _, x, y) && s == sign && *x == a && *y == b,
    ensures
        told_covered(cols, of) ==> told_covered(cols, a) && told_covered(cols, b),
{
    reveal(told_covered);
}

/// What a condition holds for is whether what it gives is true.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_is(on: On, of: Expr)
    ensures
        told_truth(on, of) == holds(told_made(on, of)),
{
    reveal(told_made);
    reveal(told_truth);
}

/// `a = b`, by the test of its two values.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_compare_said(
    me: Lowering,
    table: Table,
    of: Expr,
    sign: Sign,
    parts: (Expr, Expr),
    made: (Val, Val),
    bare: Predicate,
    r: Predicate,
)
    requires
        of.says matches Says::Compare(s, _, x, y) && s == sign && *x == parts.0 && *y == parts.1,
        value_said(me, table, parts.0, made.0),
        value_said(me, table, parts.1, made.1),
        dressed(r.formal(), bare.formal()),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(made.0, made.1, w, at, a, b) ==> true_when(
                w,
                bare,
                at,
                compare_holds(sign, a, b),
            ),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    let cols = table.layout(me.elements());
    lemma_compare_type(cols, of, sign, parts.0, parts.1);
    lemma_compare_taken(cols, of, sign, parts.0, parts.1);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            lemma_compare_made(on, of, sign, parts.0, parts.1);
            lemma_reach_parts(on, of);
            lemma_truth_is(on, of);
            let (a, b) = (told_made(on, parts.0), told_made(on, parts.1));
            assert(told_both(made.0, made.1, w, at, a, b));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                told_truth(on, of),
            ) by {
                lemma_dressed(r.formal(), bare.formal(), p);
            }
        }
    }
}

} // verus!
