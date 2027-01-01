//! What a call of a function gives when its arguments are what the meaning says, as `said`
//! has it of the other kinds.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::addresses::is_cidr;
#[cfg(verus_keep_ghost)]
use super::chosen_said::{asks_none, chooses};
#[cfg(verus_keep_ghost)]
use super::extremes_said::is_extreme;
#[cfg(verus_keep_ghost)]
use super::finds::is_match;
#[cfg(verus_keep_ghost)]
use super::included::is_in;
#[cfg(verus_keep_ghost)]
use super::listed_said::{is_appended, is_list_call};
#[cfg(verus_keep_ghost)]
use super::looked_said::is_looked;
#[cfg(verus_keep_ghost)]
use super::moved_said::{is_moved, is_now, is_parsed};
#[cfg(verus_keep_ghost)]
use super::numbers_said::is_number_call;
#[cfg(verus_keep_ghost)]
use super::parted::is_split;
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::replaced_said::is_replace;
#[cfg(verus_keep_ghost)]
use super::said::lemma_truth_is;
#[cfg(verus_keep_ghost)]
use super::texts_said::{is_shown, is_text_call};
#[cfg(verus_keep_ghost)]
use super::timed_said::is_dated;
#[cfg(verus_keep_ghost)]
use super::wholes::is_whole_call;
#[cfg(verus_keep_ghost)]
use super::zipped_said::is_zipped;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, compare_holds, held_by, is_covered, made_said, told_condition,
    told_covered, told_known, told_made, told_truth, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{is_number, is_string, like_holds};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{compared, decided, holds, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, checked, column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{
    Ty, call_made, call_of, chosen, is_condition, made as meant, parts_made, settled, unless_equal,
    written_text,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, can_hold, is_of};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether an expression is a call of this function on these arguments.
pub(in crate::spl) open spec fn calls_it(of: Expr, name: Seq<char>, args: Seq<Expr>) -> bool {
    of.says matches Says::Call(n, all) && n@ == name && all@ == args
}

/// The conditions of one argument that are proved.
pub(in crate::spl) open spec fn asks_one(name: Seq<char>) -> bool {
    name == "isnull"@ || name == "isnotnull"@ || name == "isnum"@ || name == "isstr"@
}

/// The conditions that ask something of a value and are proved.
pub(in crate::spl) open spec fn is_proved_condition(name: Seq<char>, args: Seq<Expr>) -> bool {
    ||| asks_one(name) && args.len() == 1
    ||| name == "like"@ && args.len() == 2 && args[1].says is Text
}

/// The calls that are proved, by the function and what is written.
pub(in crate::spl) open spec fn is_proved_call(name: Seq<char>, args: Seq<Expr>) -> bool {
    ||| is_proved_condition(name, args)
    ||| name == "nullif"@ && args.len() == 2
    ||| chooses(name, args.len())
    ||| asks_none(name) && args.len() == 0
    ||| is_text_call(name, args)
    ||| is_shown(name, args)
    ||| is_match(name, args)
    ||| is_cidr(name, args)
    ||| is_replace(name, args)
    ||| is_split(name, args)
    ||| is_in(name, args)
    ||| is_number_call(name, args)
    ||| is_extreme(name, args)
    ||| is_whole_call(name, args)
    ||| is_list_call(name, args)
    ||| is_appended(name, args)
    ||| is_dated(name, args)
    ||| is_now(name, args)
    ||| is_moved(name, args)
    ||| is_parsed(name, args)
    ||| is_looked(name, args)
    ||| is_zipped(name, args)
}

/// An argument is a smaller expression.
pub(in crate::spl) proof fn lemma_argument_smaller(of: Expr, i: int)
    requires
        of.says matches Says::Call(_, all) && 0 <= i < all@.len(),
    ensures
        of.says matches Says::Call(_, all) && is_smaller_than(all@[i], of),
{
    if let Says::Call(_, all) = of.says {
        assert(is_smaller_than(all@[i], all));
    }
}

/// What the meaning says of a call that looks into no list: what it gives of the values of
/// its arguments.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_call_is(on: On, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        name != "mvfilter"@,
        name != "mvmap"@,
    ensures
        told_made(on, of) == settled(
            on.cols,
            of,
            call_made(on, name, args.map_values(|e: Expr| told_made(on, e)), args),
        ),
{
    hide(crate::spl::meaning::values::macro_name);
    hide(crate::spl::meaning::values::macro_args);
    hide(crate::spl::meaning::values::unread_box);
    hide(crate::spl::meaning::values::read_values);
    hide(crate::spl::meaning::values::boxed);
    hide(crate::spl::meaning::values::name_made);
    hide(crate::spl::meaning::values::operators::compared);
    hide(crate::spl::meaning::values::operators::chained);
    hide(crate::spl::meaning::values::operators::negated);
    hide(crate::spl::meaning::values::operators::among);
    hide(crate::spl::meaning::values::element_name);
    hide(settled);
    hide(call_made);
    hide(known);
    hide(checked);
    reveal(told_made);
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(parts_made(on, of) =~= values);
    assert(call_of(on, of) == call_made(on, name, values, args));
}

/// A call that is taken takes each of its arguments.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_argument_taken(
    cols: Layout,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    i: int,
)
    requires
        calls_it(of, name, args),
        told_covered(cols, of),
        0 <= i < args.len(),
    ensures
        told_covered(cols, args[i]),
        is_proved_call(name, args),
{
    hide(crate::spl::meaning::values::typing::call_type);
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(crate::spl::meaning::values::typing::join_type);
    hide(crate::spl::meaning::values::operators::chained);
    reveal(told_covered);
    assert(is_covered(of));
    assert(is_covered(args[i]));
    assert(!checked(of).1);
    assert(!checked(args[i]).1);
}

/// A condition's call is one to the type check.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_condition_type(of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        asks_one(name) || name == "like"@ || name == "match"@ || name == "cidrmatch"@,
    ensures
        told_condition(of),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "match" "cidrmatch" "if" "case" "coalesce" "ifnull" "min" "max"
        "nullif" "split" "mvzip" "null"];
    reveal(told_condition);
    assert(is_condition(name));
}

/// What a condition gives, a call keeps.
proof fn lemma_condition_settled(cols: Layout, of: Expr, made: Meant)
    requires
        made.v is Bool || made.v is Missing,
    ensures
        settled(cols, of, made) == made,
{
}

// ---- What each of them gives
/// `isnull` and `isnotnull` choose by whether there is a value.
#[verifier::spinoff_prover]
proof fn lemma_null_made(on: On, name: Seq<char>, args: Seq<Meant>, written: Seq<Expr>)
    requires
        name == "isnull"@ || name == "isnotnull"@,
        args.len() == 1,
    ensures
        call_made(on, name, args, written) == decided(some(args[0].v) == (name == "isnotnull"@)),
{
    letters!["isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true"
        "false"];
}

/// None of these chooses.
#[verifier::spinoff_prover]
proof fn lemma_chooses_none(name: Seq<char>, args: Seq<Meant>)
    requires
        name == "isnum"@ || name == "isstr"@ || name == "like"@ || name == "match"@ || name
            == "cidrmatch"@,
    ensures
        chosen(name, args) is None,
{
    letters!["isnum" "isstr" "like" "match" "cidrmatch" "isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull"
        "nullif" "null" "true" "false"];
}

/// None of these is a function of texts.
#[verifier::spinoff_prover]
proof fn lemma_no_text_function(name: Seq<char>)
    requires
        name == "isnum"@ || name == "isstr"@ || name == "like"@ || name == "match"@ || name
            == "cidrmatch"@,
    ensures
        !calls::texts::is_one(name),
{
    letters!["isnum" "isstr" "like" "match" "cidrmatch" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1"
        "sha256" "sha512" "substr" "tostring" "trim" "upper" "urldecode"];
}

/// Nor of lists.
#[verifier::spinoff_prover]
proof fn lemma_no_list_function(name: Seq<char>)
    requires
        name == "isnum"@ || name == "isstr"@ || name == "like"@ || name == "match"@ || name
            == "cidrmatch"@,
    ensures
        !calls::lists::is_one(name),
{
    letters!["isnum" "isstr" "like" "match" "cidrmatch" "mvappend" "mvcount" "mvdedup" "mvfind" "mvindex" "mvjoin"
        "mvsort" "mvzip" "split"];
}

/// What the functions that are conditions give.
#[verifier::spinoff_prover]
proof fn lemma_conditions_give(name: Seq<char>, args: Seq<Meant>, written: Seq<Expr>)
    ensures
        name == "isnum"@ && args.len() == 1 ==> calls::conditions::given(name, args, written)
            == Some(is_number(args[0])),
        name == "isstr"@ && args.len() == 1 ==> calls::conditions::given(name, args, written)
            == Some(is_string(args[0])),
        name == "like"@ && args.len() == 2 && written_text(written[1]) is Some
            ==> calls::conditions::given(name, args, written) == Some(
            like_holds(args[0], written_text(written[1])->0),
        ),
        name == "match"@ && args.len() == 2 && written_text(written[1]) is Some
            ==> calls::conditions::given(name, args, written) == calls::conditions::matched(
            args[0],
            written_text(written[1])->0,
        ),
        name == "cidrmatch"@ && args.len() == 2 && written_text(written[0]) is Some
            ==> calls::conditions::given(name, args, written) == calls::conditions::in_net(
            written_text(written[0])->0,
            args[1],
        ),
{
    hide(like_holds);
    hide(is_number);
    hide(is_string);
    hide(calls::conditions::is_whole);
    hide(calls::conditions::matched);
    hide(calls::conditions::in_net);
    letters!["isint" "isnum" "isstr" "like" "match" "cidrmatch"];
}

/// A call of one of them is what the conditions say.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_condition_given(
    on: On,
    name: Seq<char>,
    args: Seq<Meant>,
    written: Seq<Expr>,
)
    requires
        name == "isnum"@ || name == "isstr"@ || name == "like"@ || name == "match"@ || name
            == "cidrmatch"@,
        args.len() == written.len(),
    ensures
        calls::given(on, name, args, written) == calls::conditions::given(name, args, written),
{
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    hide(calls::texts::given);
    hide(calls::lists::given);
    hide(calls::conditions::given);
    reveal(calls::given);
    lemma_no_text_function(name);
    lemma_no_list_function(name);
    assert(calls::conditions::is_one(name));
}

/// What `match` and `cidrmatch` give by what is written and the other value, where the
/// meaning says it.
pub(super) open spec fn found_by(name: Seq<char>, args: Seq<Meant>, written: Seq<Expr>) -> Option<
    Meant,
> {
    if name == "match"@ {
        calls::conditions::matched(args[0], written_text(written[1])->0)
    } else {
        calls::conditions::in_net(written_text(written[0])->0, args[1])
    }
}

/// A call of them gives it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_condition_call(
    on: On,
    of: Expr,
    name: Seq<char>,
    args: Seq<Meant>,
    written: Seq<Expr>,
)
    requires
        name == "match"@ && written_text(written[1]) is Some || name == "cidrmatch"@
            && written_text(written[0]) is Some,
        args.len() == 2,
        written.len() == 2,
        found_by(name, args, written) is Some,
    ensures
        settled(on.cols, of, call_made(on, name, args, written)) == found_by(
            name,
            args,
            written,
        )->0,
{
    hide(settled);
    hide(chosen);
    hide(calls::conditions::given);
    letters!["match" "cidrmatch"];
    lemma_chooses_none(name, args);
    lemma_condition_given(on, name, args, written);
    lemma_conditions_give(name, args, written);
    lemma_condition_settled(on.cols, of, call_made(on, name, args, written));
}

/// What each says of its first argument.
pub(in crate::spl) open spec fn condition_of(name: Seq<char>, a: Meant, args: Seq<Expr>) -> Meant {
    if name == "isnull"@ {
        decided(!some(a.v))
    } else if name == "isnotnull"@ {
        decided(some(a.v))
    } else if name == "isnum"@ {
        is_number(a)
    } else if name == "isstr"@ {
        is_string(a)
    } else {
        like_holds(a, written_text(args[1])->0)
    }
}

/// What the meaning says of a call of one of them.
#[verifier::spinoff_prover]
proof fn lemma_condition_made(on: On, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        is_proved_condition(name, args),
    ensures
        told_made(on, of) == condition_of(name, told_made(on, args[0]), args),
        told_made(on, of).ty is Bool,
{
    hide(settled);
    hide(chosen);
    hide(calls::conditions::given);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "mvfilter" "mvmap"];
    let values = args.map_values(|e: Expr| told_made(on, e));
    lemma_call_is(on, of, name, args);
    let a = told_made(on, args[0]);
    assert(values[0] == a);
    if name == "isnull"@ || name == "isnotnull"@ {
        lemma_null_made(on, name, values, args);
    } else {
        lemma_chooses_none(name, values);
        lemma_condition_given(on, name, values, args);
        lemma_conditions_give(name, values, args);
    }
    lemma_condition_settled(on.cols, of, condition_of(name, a, args));
}

/// A condition of one argument, by a test that holds where the meaning says so.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_condition_reached(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    r: Predicate,
)
    requires
        calls_it(of, name, args),
        is_proved_condition(name, args),
        told_covered(table.layout(me.elements()), args[0]) ==> forall|on: On, w: World, at: Scope|
         #[trigger]
            asked(me, table, on, w, at) && told_reach(on, args[0]) && in_64(told_made(on, args[0]))
                ==> true_when(w, r, at, holds(condition_of(name, told_made(on, args[0]), args))),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(condition_of);
    let cols = table.layout(me.elements());
    lemma_condition_type(of, name, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, name, args, 0);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            lemma_reach_part(on, of, 0);
            lemma_condition_made(on, of, name, args);
            lemma_truth_is(on, of);
        }
    }
}

/// The same by the test that is made of the argument's value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_condition_said(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    x: Val,
    r: Predicate,
)
    requires
        calls_it(of, name, args),
        is_proved_condition(name, args),
        value_said(me, table, args[0], x),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && in_64(a) ==> true_when(
                w,
                r,
                at,
                holds(condition_of(name, a, args)),
            ),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(condition_of);
    if told_covered(table.layout(me.elements()), args[0]) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, args[0]) && in_64(
                told_made(on, args[0]),
            ) implies true_when(
            w,
            r,
            at,
            holds(condition_of(name, told_made(on, args[0]), args)),
        ) by {
            assert(told_val(x, w, at, told_made(on, args[0])));
        }
    }
    lemma_condition_reached(me, table, of, name, args, r);
}

// ---- Whether a condition is decided
/// A connective is always decided.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_connective_decided(on: On, of: Expr)
    requires
        super::connected::is_connective(of),
    ensures
        some(told_made(on, of).v),
{
    reveal(told_made);
}

/// Whether an expression is a call that is always true or false: `isnull(x)` and the others
/// that ask one thing of a value, `true()` and `false()`.
pub(in crate::spl) open spec fn is_question(of: Expr) -> bool {
    ||| of.says matches Says::Call(name, args) && asks_one(name@) && calls_it(
        of,
        name@,
        seq![args@[0]],
    )
    ||| calls_it(of, "true"@, Seq::empty())
    ||| calls_it(of, "false"@, Seq::empty())
}

/// Such a call has a value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_question_decided(on: On, of: Expr)
    requires
        is_question(of),
    ensures
        some(told_made(on, of).v),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "null" "true" "false"];
    if calls_it(of, "true"@, Seq::empty()) {
        super::chosen_said::lemma_bare_made(on, of, "true"@);
    } else if calls_it(of, "false"@, Seq::empty()) {
        super::chosen_said::lemma_bare_made(on, of, "false"@);
    } else if let Says::Call(name, args) = of.says {
        lemma_condition_made(on, of, name@, seq![args@[0]]);
    }
}

/// The sign that says the opposite.
pub(in crate::spl) open spec fn opposite(sign: Sign) -> Sign {
    match sign {
        Sign::Eq => Sign::Ne,
        Sign::Ne => Sign::Eq,
        Sign::Lt => Sign::Ge,
        Sign::Ge => Sign::Lt,
        Sign::Gt => Sign::Le,
        Sign::Le => Sign::Gt,
    }
}

/// A comparison is decided where it or its opposite holds.
#[verifier::spinoff_prover]
proof fn lemma_decided_by(sign: Sign, a: Meant, b: Meant)
    ensures
        some(compared(sign, a, b)) == (compare_holds(sign, a, b) || compare_holds(
            opposite(sign),
            a,
            b,
        )),
{
    hide(crate::spl::meaning::values::operators::standing);
    hide(crate::spl::meaning::values::operators::lists_equal);
}

/// What a comparison is.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_comparison_decided(on: On, of: Expr, sign: Sign, a: Expr, b: Expr)
    requires
        of.says matches Says::Compare(s, _, x, y) && s == sign && *x == a && *y == b,
    ensures
        some(told_made(on, of).v) == (compare_holds(sign, told_made(on, a), told_made(on, b))
            || compare_holds(opposite(sign), told_made(on, a), told_made(on, b))),
{
    hide(compared);
    reveal(told_made);
    lemma_decided_by(sign, told_made(on, a), told_made(on, b));
}

/// The two sides of a comparison that is taken are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_sides_taken(cols: Layout, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Compare(_, _, x, y) && *x == a && *y == b,
        told_covered(cols, of),
    ensures
        told_covered(cols, a),
        told_covered(cols, b),
{
    reveal(told_covered);
}

// ---- `nullif`
/// What is known of it, and its type, are those of its first argument.
#[verifier::spinoff_prover]
proof fn lemma_nullif_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "nullif"@, args),
        args.len() == 2,
    ensures
        told_known(cols, of) == told_known(cols, args[0]),
        !told_condition(args[0]) ==> told_type(of) == told_type(args[0]),
        !told_condition(args[0]) ==> !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(crate::spl::meaning::values::typing::function_column);
    letters!["nullif" "mvfilter" "mvmap" "if" "case" "validate" "coalesce" "ifnull" "min" "max"
        "split"];
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
}

/// What it gives of two values.
#[verifier::spinoff_prover]
proof fn lemma_nullif_chosen(on: On, args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == 2,
    ensures
        call_made(on, "nullif"@, args, written) == unless_equal(args[0], args[1]),
{
    letters!["nullif" "if" "case" "validate" "coalesce" "ifnull"];
}

/// A value that its column can hold is as it was, when a call has settled it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_held_settled(cols: Layout, of: Expr, made: Meant, list: bool)
    requires
        can_hold(column(known(cols, of).kind, list), made.v),
    ensures
        settled(cols, of, made) == made,
{
    let kind = known(cols, of).kind;
    if !(kind is Time) && !(made.v is Missing) {
        match made.v {
            Value::List(items) => {
                assert forall|i: int| 0 <= i < items.len() implies crate::spl::meaning::plain(
                    #[trigger] items[i],
                ) == items[i] by {
                    assert(listed(made.v)[i] == items[i]);
                    assert(is_of(kind, listed(made.v)[i]));
                }
                assert(items.map_values(|v: Value| crate::spl::meaning::plain(v)) =~= items);
            },
            v => {
                assert(listed(v)[0] == v);
                assert(is_of(kind, listed(v)[0]));
            },
        }
    }
}

/// `nullif`, as the first value where the two are not equal.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_nullif_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    y: Val,
    r: Val,
)
    requires
        calls_it(of, "nullif"@, args),
        args.len() == 2,
        value_said(me, table, args[0], x),
        value_said(me, table, args[1], y),
        r.kind == x.kind && r.list == x.list && r.types == x.types && r.check == x.check
            && r.whole_of is None,
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            super::sides::told_both(x, y, w, at, a, b) ==> crate::told::worth(
                w,
                r.term,
                at,
                unless_equal(a, b).v,
            ),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(unless_equal);
    hide(settled);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "nullif"@, args, 0);
        lemma_argument_taken(cols, of, "nullif"@, args, 1);
        lemma_nullif_known(cols, of, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_reach_part(on, of, 0);
            lemma_reach_part(on, of, 1);
            let (a, b) = (told_made(on, args[0]), told_made(on, args[1]));
            assert(told_val(x, w, at, a) && told_val(y, w, at, b));
            assert(super::sides::told_both(x, y, w, at, a, b));
            letters!["nullif" "mvfilter" "mvmap"];
            let values = args.map_values(|e: Expr| told_made(on, e));
            lemma_call_is(on, of, "nullif"@, args);
            lemma_nullif_chosen(on, values, args);
            let made = unless_equal(a, b);
            lemma_unless_equal(a, b);
            if made.v is Missing {
                assert(listed(made.v) == seq![made.v]);
            }
            assert(held_by(x.kind, x.list, made.v));
            assert(known(on.cols, of).kind == x.kind) by {
                reveal(told_known);
            }
            lemma_held_settled(on.cols, of, made, x.list);
        }
    }
}

/// It gives the first value or nothing.
proof fn lemma_unless_equal(a: Meant, b: Meant)
    ensures
        unless_equal(a, b) == a || unless_equal(a, b) == (Meant { v: Value::Missing, ty: Ty::Str }),
{
}

} // verus!
