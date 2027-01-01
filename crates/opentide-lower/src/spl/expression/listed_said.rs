//! What a call of a function of lists gives when its first argument is what the meaning says:
//! `mvcount`, `mvindex`, `mvjoin`, `mvsort`, `mvdedup` and `mvfind`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken, lemma_call_is};
#[cfg(verus_keep_ghost)]
use super::chosen_said::{as_known, told_vals};
#[cfg(verus_keep_ghost)]
use super::finds::is_found;
#[cfg(verus_keep_ghost)]
use super::listed::{
    at_place, by_key, cut_out, in_a_row, in_line, of_all, once, only, part_from, shaped, stands_at,
};
#[cfg(verus_keep_ghost)]
use super::listed_calls::Of;
#[cfg(verus_keep_ghost)]
use super::reach::{
    in_64, lemma_reach_list, lemma_reach_part, lemma_reach_text, told_reach, within_ascii_case,
};
#[cfg(verus_keep_ghost)]
use super::said::lemma_text_made;
#[cfg(verus_keep_ghost)]
use super::sides::{as_its_text, lemma_no_list, lemma_side, lemma_typed_text, of_a_list, side};
#[cfg(verus_keep_ghost)]
use super::texts_said::{lemma_text_side, lemma_texts_of, place_written};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Types, Val, asked, has, made_said, told_condition, told_covered, told_known,
    told_made, told_type, told_val, types_of, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{how_many, over_each, per_text, together};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::{
    all_values, beyond_ascii_case, count, element, elements, finds, first_found, first_of_each,
    found_at, in_order, join, once_each, reads, seen,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, items, made_text, many, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{
    Checked, call_type, column, function_column, known, text_if,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, chosen, settled, written_text, written_whole};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, can_hold, is_of, plain};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, placed, position_of, present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, listed, one, texts};
use vstd::prelude::*;

verus! {

// ---- Any call whose arguments are values
/// What a call gives, as the column that is known of it has it.
pub(super) open spec fn given_as(kind: Kind, made: Meant) -> Meant {
    Meant { v: as_known(kind, made.v), ty: made.ty }
}

/// What a call has settled is what its column has.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_settled_as(cols: Layout, of: Expr, made: Meant, kind: Kind, list: bool)
    requires
        known(cols, of).kind == kind,
        can_hold(column(kind, list), as_known(kind, made.v)),
    ensures
        settled(cols, of, made) == given_as(kind, made),
{
    if !(kind is Time) {
        if let Value::List(all) = made.v {
            assert forall|i: int| 0 <= i < all.len() implies plain(#[trigger] all[i]) == all[i] by {
                assert(listed(made.v)[i] == all[i]);
                assert(is_of(kind, listed(made.v)[i]));
            }
            assert(all.map_values(|v: Value| plain(v)) =~= all);
        }
    }
}

/// What the meaning gives of a call, by the values of its arguments.
pub(super) open spec fn made_of(on: On, name: Text, args: Seq<Expr>) -> Meant {
    call_made(on, name, args.map_values(|e: Expr| told_made(on, e)), args)
}

/// Whether what is known of a call's value is what the search alone says of it.
pub(super) open spec fn known_as(cols: Layout, of: Expr, r: Val) -> bool {
    &&& !told_condition(of)
    &&& r.kind == told_known(cols, of).kind
    &&& r.list == told_known(cols, of).list
    &&& r.check.says() == told_type(of)
}

/// A call whose value is what the meaning gives of its arguments' values is what it says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_call_said(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Text,
    args: Seq<Expr>,
    r: Val,
)
    requires
        calls_it(of, name, args),
        name != "mvfilter"@ && name != "mvmap"@,
        told_covered(table.layout(me.elements()), of) ==> {
            &&& known_as(table.layout(me.elements()), of, r)
            &&& forall|on: On, w: World, at: Scope| #[trigger]
                asked(me, table, on, w, at) && told_reach(on, of) ==> told_val(
                    r,
                    w,
                    at,
                    given_as(r.kind, made_of(on, name, args)),
                ) && !(made_of(on, name, args).ty is Bool)
        },
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(settled);
    hide(as_known);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_call_is(on, of, name, args);
            let made = made_of(on, name, args);
            assert(told_val(r, w, at, given_as(r.kind, made)));
            assert(known(on.cols, of).kind == r.kind) by {
                reveal(told_known);
            }
            lemma_settled_as(on.cols, of, made, r.kind, r.list);
        }
    }
}

// ---- Which calls
/// `mvjoin` by what is not a written text: it is computed in the row.
pub(in crate::spl) open spec fn is_joined_by(name: Text, args: Seq<Expr>) -> bool {
    name == "mvjoin"@ && args.len() == 2 && !(args[1].says is Text)
}

/// The functions of one list that are proved.
pub(in crate::spl) open spec fn is_list_call(name: Text, args: Seq<Expr>) -> bool {
    ||| (name == "mvcount"@ || name == "mvsort"@ || name == "mvdedup"@) && args.len() == 1
    ||| name == "mvindex"@ && args.len() == 2 && place_written(args[1]) is Some
    ||| name == "mvindex"@ && args.len() == 3 && (place_written(args[1]) matches Some(first)
        && place_written(args[2]) matches Some(last) && in_line(first, last))
    ||| name == "mvjoin"@ && args.len() == 2 && args[1].says is Text
    ||| name == "mvfind"@ && args.len() == 2 && (args[1].says matches Says::Text(p) && reads(p@))
}

/// Whether the values of a list are texts.
pub(in crate::spl) open spec fn all_texts(a: Meant) -> bool {
    several(a) ==> forall|i: int| 0 <= i < items(a).len() ==> #[trigger] items(a)[i] is Str
}

impl Of<'_> {
    /// Whether a call is one of it.
    pub(super) open spec fn names(self, name: Text, args: Seq<Expr>) -> bool {
        match self {
            Of::Count => name == "mvcount"@ && args.len() == 1,
            Of::At(i) => name == "mvindex"@ && args.len() == 2 && place_written(args[1]) == Some(
                i as int,
            ),
            Of::Part(first, last) => {
                &&& name == "mvindex"@ && args.len() == 3
                &&& place_written(args[1]) == Some(first as int)
                &&& place_written(args[2]) == Some(last as int)
                &&& in_line(first as int, last as int)
            },
            Of::Joined(by) => name == "mvjoin"@ && args.len() == 2 && written_text(args[1]) == Some(
                by@,
            ),
            Of::Sorted => name == "mvsort"@ && args.len() == 1,
            Of::Once => name == "mvdedup"@ && args.len() == 1,
            Of::Found(p) => name == "mvfind"@ && args.len() == 2 && written_text(args[1]) == Some(
                p@,
            ),
        }
    }

    /// What the meaning says that it gives, kept apart so that a proof that puts parts
    /// together does not unfold it.
    #[verifier::opaque]
    pub(super) open spec fn gives(self, a: Meant) -> Meant {
        match self {
            Of::Count => count(a),
            Of::At(i) => element(a, i as int),
            Of::Part(first, last) => elements(a, first as int, last as int)->0,
            Of::Joined(by) => join(a, Meant { v: Value::Str(by@), ty: Ty::Str }),
            Of::Sorted => in_order(a),
            Of::Once => once_each(a),
            Of::Found(p) => found_at(a, p@)->0,
        }
    }

    /// Whether a row's value is one of which something is said.
    pub(super) open spec fn reached(self, a: Meant) -> bool {
        match self {
            Of::Sorted | Of::Once => all_texts(a),
            Of::Found(p) => reads(p@) && within_ascii_case(a, p@),
            _ => true,
        }
    }

    /// What its column holds.
    pub(super) open spec fn holds(self, kind: Kind, list: bool) -> Kind {
        match self {
            Of::Count | Of::Found(_) => Kind::Num,
            Of::Joined(_) if list => text_if(kind is Str),
            _ => kind,
        }
    }

    /// Whether it may be several values.
    pub(super) open spec fn has_several(self, list: bool) -> bool {
        (self is Part || self is Sorted || self is Once) && list
    }

    /// The type that Splunk's check finds of it.
    pub(super) open spec fn checks(self) -> Checked {
        if self is Count || self is Found {
            Checked::Num
        } else {
            Checked::Str
        }
    }

    /// The types it may have.
    pub(super) open spec fn may_be(self, x: Val) -> Types {
        if self is Count || self is Found {
            types_of(Kind::Num)
        } else {
            Types { field: x.types.field, num: x.types.num, text: x.types.text || x.list }
        }
    }

    /// Whether what it gives is told by the type that a row's value has: one of a list of
    /// numbers is a text.
    pub(super) open spec fn is_guessed(self, x: Val) -> bool {
        &&& x.list && x.kind is Num
        &&& self is At || self is Part || self is Sorted || self is Once
    }
}

// ---- What the meaning calls
/// The name is none of those that the meaning tells by themselves.
#[verifier::spinoff_prover]
proof fn lemma_no_other(how: Of, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args) || name == "mvjoin"@,
    ensures
        name != "mvfilter"@,
        name != "mvmap"@,
        name != "split"@,
        name != "if"@,
        name != "case"@,
        name != "validate"@,
        name != "coalesce"@,
        name != "ifnull"@,
        name != "nullif"@,
        !calls::texts::is_one(name),
        calls::lists::is_one(name),
        forall|args: Seq<Meant>| #[trigger] chosen(name, args) is None,
{
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull" "null" "true"
        "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1" "sha256" "sha512"
        "substr" "tostring" "trim" "upper" "urldecode"];
}

/// What the functions of lists give of one.
#[verifier::spinoff_prover]
proof fn lemma_lists_give(how: Of, name: Text, args: Seq<Meant>, written: Seq<Expr>)
    requires
        how.names(name, written),
        args.len() == written.len(),
        how matches Of::Joined(by) ==> args[1] == (Meant { v: Value::Str(by@), ty: Ty::Str }),
        how.reached(args[0]),
    ensures
        calls::lists::given(name, args, written) == Some(how.gives(args[0])),
{
    hide(count);
    hide(element);
    hide(join);
    hide(in_order);
    hide(once_each);
    hide(reads);
    hide(beyond_ascii_case);
    hide(calls::lists::zipped);
    hide(calls::lists::splits);
    hide(first_found);
    reveal(Of::gives);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvappend" "mvzip" "split"];
    match how {
        Of::Part(first, last) => {
            assert(written_whole(written[1]) == Some(first as int));
            assert(written_whole(written[2]) == Some(last as int));
        },
        _ => {},
    }
}

/// What the meaning gives of a call.
#[verifier::spinoff_prover]
proof fn lemma_given(on: On, how: Of, name: Text, args: Seq<Meant>, written: Seq<Expr>)
    requires
        how.names(name, written),
        args.len() == written.len(),
        how matches Of::Joined(by) ==> args[1] == (Meant { v: Value::Str(by@), ty: Ty::Str }),
        how.reached(args[0]),
    ensures
        call_made(on, name, args, written) == how.gives(args[0]),
{
    hide(chosen);
    hide(calls::lists::given);
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    reveal(calls::given);
    lemma_no_other(how, name, written);
    lemma_lists_give(how, name, args, written);
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_column(how: Of, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args),
    ensures
        forall|columns: Seq<Column>, types: Seq<Checked>|
            columns.len() == args.len() ==> #[trigger] function_column(name, columns, types, args)
                == column(
                how.holds(columns[0].kind, columns[0].list),
                how.has_several(columns[0].list),
            ),
{
    hide(crate::spl::meaning::values::typing::picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in" "split"
        "mvzip" "mvdedup" "mvsort" "mvindex"];
}

/// The type that Splunk's check finds of it.
#[verifier::spinoff_prover]
proof fn lemma_type(how: Of, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args),
    ensures
        forall|types: Seq<Checked>| #[trigger] call_type(name, types) == how.checks(),
{
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "in" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind"];
    letters!["lower" "upper" "len" "substr" "replace" "trim" "ltrim" "rtrim" "urldecode" "md5" "sha1"
        "sha256" "sha512" "tostring" "strftime" "printf" "mvappend" "mvmap" "mvfilter"];
}

/// What is known of such a call.
#[verifier::spinoff_prover]
proof fn lemma_call_known(cols: Layout, of: Expr, how: Of, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        how.names(name, args),
    ensures
        ({
            let first = told_known(cols, args[0]);
            told_known(cols, of) == column(
                how.holds(first.kind, first.list),
                how.has_several(first.list),
            )
        }),
{
    hide(function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    lemma_no_other(how, name, args);
    lemma_column(how, name, args);
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_call_checked(of: Expr, how: Of, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        how.names(name, args),
    ensures
        told_type(of) == how.checks(),
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(call_type);
    lemma_no_other(how, name, args);
    lemma_type(how, name, args);
    reveal(told_type);
    reveal(told_condition);
}

// ---- What the terms are worth
/// The values of an argument.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_values(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        several(a) == (a.v is List),
        gone(a) == (a.v is Missing),
        a.v is List ==> x.list && !(x.kind is Time),
        a.v is List ==> listed(a.v).len() >= 2,
        one(a.v) == a.v,
        listed(a.v).len() <= i64::MAX,
        !(a.v is Missing) ==> items(a) == listed(a.v),
        a.v matches Value::List(all) ==> forall|i: int|
            0 <= i < all.len() ==> of_a_list(#[trigger] all[i]),
        !(a.v is List) ==> listed(a.v) == seq![a.v],
{
    lemma_text_side(x, w, at, a);
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
}

/// `mvcount`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_count_worth(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        how_many(side(a)) == Of::Count.gives(a).v,
        Of::Count.gives(a).v is Missing || Of::Count.gives(a).v is Int,
        Of::Count.gives(a).ty is Num,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
}

/// `mvindex` of one place.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_at_worth(x: Val, w: World, at: Scope, a: Meant, i: i64)
    requires
        told_val(x, w, at, a),
    ensures
        at_place(a.v, i as int) == Of::At(i).gives(a).v,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
}

/// `mvindex` of two.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_worth(x: Val, w: World, at: Scope, a: Meant, first: i64, last: i64)
    requires
        told_val(x, w, at, a),
        in_line(first as int, last as int),
    ensures
        super::listed::is_flat(part_from(a.v, first as int, last as int)),
        shaped(part_from(a.v, first as int, last as int)) == Of::Part(first, last).gives(a).v,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    let all = listed(a.v);
    if !(a.v is Missing) {
        let cut = cut_out(all, first as int, last as int);
        assert forall|i: int| 0 <= i < cut.len() implies !(#[trigger] cut[i] is List) && !(
        cut[i] is Missing) by {
            assert(all.contains(cut[i]));
            let k = choose|k: int| 0 <= k < all.len() && all[k] == cut[i];
            if a.v is List {
                assert(of_a_list(all[k]));
            }
        }
    }
}

/// The same by any text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_join_text(x: Val, w: World, at: Scope, a: Meant, by: Text)
    requires
        told_val(x, w, at, a),
    ensures
        ({
            let single = only(side(a));
            (if single is Missing {
                together(listed(side(a)), by)
            } else {
                single
            }) == plain(join(a, Meant { v: Value::Str(by), ty: Ty::Str }).v)
        }),
{
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    lemma_text_side(x, w, at, a);
    assert(text_given(Meant { v: Value::Str(by), ty: Ty::Str }) == Some(by));
    if let Value::List(all) = a.v {
        lemma_texts_of(all);
    } else if a.v is Missing {
        let l = listed(side(a));
        assert(l =~= seq![Value::Missing]);
        reveal_with_fuel(opentide_semantics::function::all_texts, 2);
        assert(l.last() is Missing);
    }
}

/// `mvjoin` of a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_join_worth(x: Val, w: World, at: Scope, a: Meant, by: &str)
    requires
        told_val(x, w, at, a),
    ensures
        ({
            let single = only(side(a));
            let whole = per_text(Value::Str(by@), |by: Text| together(listed(side(a)), by));
            (if single is Missing {
                whole
            } else {
                single
            }) == plain(Of::Joined(by).gives(a).v)
        }),
        !(Of::Joined(by).gives(a).v is List) || !x.list,
        a.v is List || Of::Joined(by).gives(a).v == a.v,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    lemma_join_text(x, w, at, a, by@);
}

/// Texts are in one order by their keys and by themselves.
proof fn lemma_placed_texts(
    of: Seq<Value>,
    x: Value,
    f: spec_fn(Value, Value) -> Order,
    g: spec_fn(Value, Value) -> Order,
)
    requires
        forall|a: Value, b: Value| a is Str && b is Str ==> #[trigger] f(a, b) == g(a, b),
        x is Str,
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Str,
    ensures
        placed(of, x, f) == placed(of, x, g),
        placed(of, x, f).len() == of.len() + 1,
        forall|i: int| 0 <= i <= of.len() ==> #[trigger] placed(of, x, f)[i] is Str,
    decreases of.len(),
{
    if of.len() > 0 {
        assert(of[of.len() - 1] is Str);
        assert(f(of.last(), x) == g(of.last(), x));
        lemma_placed_texts(of.drop_last(), x, f, g);
    }
}

proof fn lemma_sorted_texts(
    of: Seq<Value>,
    f: spec_fn(Value, Value) -> Order,
    g: spec_fn(Value, Value) -> Order,
)
    requires
        forall|a: Value, b: Value| a is Str && b is Str ==> #[trigger] f(a, b) == g(a, b),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Str,
    ensures
        sorted(of, f) == sorted(of, g),
        sorted(of, f).len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] sorted(of, f)[i] is Str,
    decreases of.len(),
{
    if of.len() > 0 {
        assert(of[of.len() - 1] is Str);
        lemma_sorted_texts(of.drop_last(), f, g);
        lemma_placed_texts(sorted(of.drop_last(), f), of.last(), f, g);
    }
}

/// The texts of texts are themselves.
proof fn lemma_own_texts(all: Seq<Value>)
    requires
        forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] is Str,
    ensures
        over_each(Value::List(all), |v: Value| as_its_text(v)) == Value::List(all),
{
    let of = all.map_values(|v: Value| as_its_text(v));
    assert(of =~= all) by {
        assert forall|i: int| 0 <= i < all.len() implies of[i] == all[i] by {
            assert(all[i] is Str);
            assert(one(all[i]) == all[i]);
        }
    }
    lemma_all_present(all);
}

/// Values that are all there are all of them.
pub(super) proof fn lemma_all_present(all: Seq<Value>)
    requires
        forall|i: int| 0 <= i < all.len() ==> !(#[trigger] all[i] is Missing),
    ensures
        present(all) == all,
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        assert(!(all[all.len() - 1] is Missing));
        lemma_all_present(all.drop_last());
        assert(all.drop_last().push(all.last()) =~= all);
    } else {
        assert(present(all) =~= all);
    }
}

/// `mvsort` of a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sort_worth(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        all_texts(a),
    ensures
        ({
            let single = only(a.v);
            let v = of_all(over_each(side(a), |v: Value| as_its_text(v)), by_key());
            (if single is Missing {
                v
            } else {
                single
            }) == Of::Sorted.gives(a).v
        }),
        Of::Sorted.gives(a).v matches Value::List(r) ==> a.v is List && r.len() == listed(a.v).len()
            && forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] is Str,
        a.v is List ==> Of::Sorted.gives(a).v is List && Of::Sorted.gives(a).ty is Str,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if let Value::List(all) = a.v {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] is Str by {
            assert(items(a)[i] is Str);
        }
        lemma_own_texts(all);
        let f = |a: Value, b: Value| keys(key(a), key(b));
        let g = |a: Value, b: Value| texts(text_in(a), text_in(b));
        lemma_sorted_texts(all, f, g);
    }
}

/// The values that are met first are those without repeats.
#[verifier::spinoff_prover]
proof fn lemma_firsts(all: Seq<Value>, n: nat)
    requires
        n <= all.len(),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] is Str,
    ensures
        first_of_each(all, n) == different(all.take(n as int)),
        first_of_each(all, n).len() <= n,
        n > 0 ==> first_of_each(all, n).len() > 0,
        forall|i: int|
            0 <= i < first_of_each(all, n).len() ==> #[trigger] first_of_each(all, n)[i] is Str,
        forall|v: Value|
            v is Str ==> #[trigger] has_key(first_of_each(all, n), v) == exists|j: int|
                0 <= j < n && text_in(#[trigger] all[j]) == text_in(v),
    decreases n,
{
    if n == 0 {
        assert(all.take(0) =~= Seq::<Value>::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_firsts(all, m);
        let before = first_of_each(all, m);
        assert(all.take(n as int).drop_last() =~= all.take(m as int));
        let last = all[m as int];
        assert(all.take(n as int).last() == last);
        assert(has_key(before, last) == seen(all, m as int));
        let after = first_of_each(all, n);
        assert forall|v: Value| v is Str implies #[trigger] has_key(after, v) == exists|j: int|
            0 <= j < n && text_in(#[trigger] all[j]) == text_in(v) by {
            assert(has_key(before, v) == exists|j: int|
                0 <= j < m && text_in(#[trigger] all[j]) == text_in(v));
            if has_key(before, v) {
                let i = choose|i: int| 0 <= i < before.len() && key(#[trigger] before[i]) == key(v);
                assert(after[i] == before[i]);
            }
            if has_key(after, v) && !has_key(before, v) {
                let i = choose|i: int| 0 <= i < after.len() && key(#[trigger] after[i]) == key(v);
                assert(i < before.len() ==> after[i] == before[i]);
                assert(text_in(all[m as int]) == text_in(v));
            }
            if exists|j: int| 0 <= j < n && text_in(#[trigger] all[j]) == text_in(v) {
                let j = choose|j: int| 0 <= j < n && text_in(#[trigger] all[j]) == text_in(v);
                if j == m {
                    if seen(all, m as int) {
                        let k = choose|k: int|
                            0 <= k < m && text_in(#[trigger] all[k]) == text_in(all[m as int]);
                        assert(text_in(all[k]) == text_in(v));
                    } else {
                        assert(after[before.len() as int] == last);
                    }
                }
            }
        }
    }
}

/// `mvdedup` of a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_once_worth(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        all_texts(a),
    ensures
        ({
            let v = of_all(a.v, once());
            &&& super::listed::is_flat(v)
            &&& shaped(v) == Of::Once.gives(a).v
        }),
        Of::Once.gives(a).v matches Value::List(r) ==> a.v is List && 2 <= r.len() <= listed(
            a.v,
        ).len() && forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] is Str,
        a.v is List && !(Of::Once.gives(a).v is List) ==> Of::Once.gives(a).v is Str,
        a.v is List ==> Of::Once.gives(a).ty is Str,
{
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if let Value::List(all) = a.v {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] is Str by {
            assert(items(a)[i] is Str);
        }
        lemma_firsts(all, all.len());
        assert(all.take(all.len() as int) =~= all);
        let r = first_of_each(all, all.len());
        assert(r.len() > 0 ==> r[0] is Str);
    } else {
        if !(a.v is Missing) {
            let s = a.v;
            reveal_with_fuel(different, 2);
            assert(seq![s].drop_last() =~= Seq::<Value>::empty());
            assert(Seq::<Value>::empty().push(s) =~= seq![s]);
            assert(different(seq![s]) =~= seq![s]);
        }
    }
}

/// One value is there or is not.
pub(super) proof fn lemma_one_present(s: Value)
    ensures
        present(seq![s]) == if s is Missing {
            Seq::<Value>::empty()
        } else {
            seq![s]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![s].drop_last() =~= Seq::<Value>::empty());
    assert(present(seq![s]) =~= if s is Missing {
        Seq::<Value>::empty()
    } else {
        seq![s]
    });
}

/// Whether a pattern is found in a value.
pub(super) open spec fn found_in(p: Text) -> spec_fn(Value) -> Value {
    |v: Value| Value::Bool(is_found(v, p))
}

/// Where the first is in which it is.
proof fn lemma_first_found(all: Seq<Value>, own: Seq<Value>, p: Text, i: nat)
    requires
        all.len() == own.len(),
        all.len() <= i64::MAX,
        forall|k: int|
            0 <= k < all.len() ==> #[trigger] own[k] == Value::Bool(finds(p, text_in(all[k]))),
    ensures
        position_of(own, Value::Bool(true), i) == match first_found(all, p, i) {
            Some(k) => Value::Int(k as int),
            None => Value::Missing,
        },
        first_found(all, p, i) matches Some(k) ==> k < all.len(),
    decreases all.len() - i,
{
    hide(finds);
    if i < all.len() {
        assert(own[i as int] == Value::Bool(finds(p, text_in(all[i as int]))));
        lemma_first_found(all, own, p, i + 1);
    }
}

/// `mvfind`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_found_worth(x: Val, w: World, at: Scope, a: Meant, p: &str)
    requires
        told_val(x, w, at, a),
        reads(p@) && within_ascii_case(a, p@),
    ensures
        ({
            let v = over_each(side(a), found_in(p@));
            &&& !(v is Str)
            &&& stands_at(v, Value::Bool(true)) == Of::Found(p).gives(a).v
        }),
        Of::Found(p).gives(a).v is Missing || Of::Found(p).gives(a).v is Int,
        Of::Found(p).gives(a).ty is Num,
{
    hide(finds);
    hide(reads);
    hide(beyond_ascii_case);
    reveal(Of::gives);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if reads(p@) {
        if a.v is Missing {
            assert(items(a) =~= Seq::empty());
        } else {
            let all = listed(side(a));
            let own = all.map_values(found_in(p@));
            assert forall|k: int| 0 <= k < items(a).len() implies #[trigger] own[k] == Value::Bool(
                finds(p@, text_in(items(a)[k])),
            ) by {
                lemma_typed_text(x, w, at, a, k);
            }
            lemma_all_present(own);
            lemma_first_found(items(a), own, p@, 0);
        }
    }
}

// ---- What a call is
/// Whether what is given of several values is held by the column.
spec fn is_of_several(how: Of, a: Meant, made: Meant) -> bool {
    let v = made.v;
    &&& how is Count || how is Found ==> made.ty is Num && (v is Int || v is Missing)
    &&& !(how is Count || how is Found) ==> made.ty is Str
    &&& v is List ==> how is Part || how is Sorted || how is Once
    &&& how is Joined ==> v is Str
    &&& v matches Value::List(r) ==> 2 <= r.len() <= listed(a.v).len() && forall|i: int|
        0 <= i < r.len() ==> #[trigger] r[i] is Str || listed(a.v).contains(r[i])
    &&& !(v is List) && !(v is Missing) && !(how is Count || how is Found || how is Joined)
        ==> v is Str || listed(a.v).contains(v)
}

/// `mvindex` of several values.
#[verifier::spinoff_prover]
proof fn lemma_place_told(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        a.v is List,
        how is At || how is Part,
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
    ensures
        is_of_several(how, a, how.gives(a)),
{
    lemma_values(x, w, at, a);
    reveal(Of::gives);
}

/// `mvjoin` of several values.
#[verifier::spinoff_prover]
proof fn lemma_joined_told(by: &str, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        a.v is List ==> is_of_several(Of::Joined(by), a, Of::Joined(by).gives(a)),
        !(a.v is List) ==> Of::Joined(by).gives(a) == a || (a.v is Missing && Of::Joined(by).gives(
            a,
        ) == (Meant { v: Value::Missing, ty: Ty::Str })),
{
    lemma_values(x, w, at, a);
    reveal(Of::gives);
    assert(text_given(Meant { v: Value::Str(by@), ty: Ty::Str }) == Some(by@));
}

/// What such a function gives of several values is held by its column.
#[verifier::spinoff_prover]
proof fn lemma_list_told(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.reached(a),
        a.v is List,
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
    ensures
        is_of_several(how, a, how.gives(a)),
{
    hide(told_val);
    match how {
        Of::Sorted => lemma_sort_worth(x, w, at, a),
        Of::Once => lemma_once_worth(x, w, at, a),
        Of::Found(p) => lemma_found_worth(x, w, at, a, p),
        Of::Count => lemma_count_worth(x, w, at, a),
        Of::Joined(by) => lemma_joined_told(by, x, w, at, a),
        _ => lemma_place_told(how, x, w, at, a),
    }
    if how is Sorted {
        lemma_values(x, w, at, a);
    }
}

/// `mvindex`, `mvsort` and `mvdedup` of one value.
#[verifier::spinoff_prover]
proof fn lemma_place_of_one(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !(a.v is List),
        how is At || how is Part || how is Sorted || how is Once,
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
    ensures
        how.gives(a) == a || (how.gives(a) == (Meant { v: Value::Missing, ty: Ty::Str })),
        how is Sorted || how is Once ==> how.gives(a) == a,
{
    lemma_values(x, w, at, a);
    reveal(Of::gives);
}

/// The same of one value, and of nothing.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_told(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.reached(a),
        !(a.v is List),
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
    ensures
        how is Count || how is Found ==> how.gives(a).ty is Num && (how.gives(a).v is Int
            || how.gives(a).v is Missing),
        !(how is Count || how is Found) ==> how.gives(a) == a || (how.gives(a) == (Meant {
            v: Value::Missing,
            ty: Ty::Str,
        })),
        how is Joined || how is Sorted || how is Once ==> how.gives(a).v == a.v,
{
    hide(told_val);
    match how {
        Of::Found(p) => lemma_found_worth(x, w, at, a, p),
        Of::Count => lemma_count_worth(x, w, at, a),
        Of::Joined(by) => lemma_joined_told(by, x, w, at, a),
        _ => lemma_place_of_one(how, x, w, at, a),
    }
}

/// What such a function gives is a value of its column.
#[verifier::spinoff_prover]
proof fn lemma_answer_told(how: Of, x: Val, r: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.reached(a),
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
        !how.is_guessed(x),
        plainly(r.term.formal()),
        worth(w, r.term, at, given_as(r.kind, how.gives(a)).v),
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(x),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, how.gives(a))),
        !(how.gives(a).ty is Bool),
{
    let made = how.gives(a);
    let v = given_as(r.kind, made).v;
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if a.v is List {
        lemma_list_told(how, x, w, at, a);
        if let Value::List(all) = made.v {
            assert forall|i: int| 0 <= i < all.len() implies of_a_list(#[trigger] all[i]) && is_of(
                r.kind,
                all[i],
            ) by {
                lemma_one_of(x, w, at, a, all[i]);
            }
            assert(one(v) == v);
        } else if !(made.v is Missing) {
            lemma_one_of(x, w, at, a, made.v);
            assert(listed(v) =~= seq![v]);
        }
    } else {
        lemma_one_told(how, x, w, at, a);
        if !(made.v is Missing) {
            assert(listed(v) =~= seq![v]);
            if made == a {
                assert(is_of(x.kind, listed(a.v)[0]));
            }
        }
    }
}

/// One of the values of a list, or a text, is held where the list is.
proof fn lemma_one_of(x: Val, w: World, at: Scope, a: Meant, v: Value)
    requires
        told_val(x, w, at, a),
        a.v is List,
    ensures
        listed(a.v).contains(v) ==> of_a_list(v) && is_of(x.kind, v) && one(v) == v && plain(v)
            == v,
{
    lemma_values(x, w, at, a);
    if listed(a.v).contains(v) {
        let i = choose|i: int| 0 <= i < listed(a.v).len() && listed(a.v)[i] == v;
        assert(of_a_list(listed(a.v)[i]));
        assert(is_of(x.kind, listed(a.v)[i]));
    }
}

/// It holds no time where its column holds none, but for `mvjoin`, whose column is of texts
/// where its list may be several.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_no_time(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.reached(a),
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
        !(how is Joined && x.list),
    ensures
        given_as(how.holds(x.kind, x.list), how.gives(a)).v == how.gives(a).v,
{
    lemma_values(x, w, at, a);
    let v = how.gives(a).v;
    if a.v is List {
        lemma_list_told(how, x, w, at, a);
        lemma_one_of(x, w, at, a, v);
    } else {
        lemma_one_told(how, x, w, at, a);
        if v == a.v && !(v is Missing) {
            assert(is_of(x.kind, listed(a.v)[0]));
        }
    }
}

/// Its value at a row.
#[verifier::spinoff_prover]
proof fn lemma_list_row(
    me: Lowering,
    table: Table,
    of: Expr,
    how: Of,
    call: (Text, Seq<Expr>),
    x: Val,
    r: Val,
    on: On,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, call.0, call.1),
        how.names(call.0, call.1),
        how matches Of::Found(p) ==> reads(p@),
        !how.is_guessed(x),
        value_said(me, table, call.1[0], x),
        told_covered(table.layout(me.elements()), call.1[0]),
        asked(me, table, on, w, at),
        told_reach(on, of),
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && how.reached(a) ==> worth(
                w,
                r.term,
                at,
                given_as(r.kind, how.gives(a)).v,
            ),
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(x),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, made_of(on, call.0, call.1))),
        !(made_of(on, call.0, call.1).ty is Bool),
{
    let (name, args) = call;
    assert(args.len() > 0);
    lemma_reach_part(on, of, 0);
    lemma_reach_text(on, of);
    lemma_reach_list(on, of);
    let a = told_made(on, args[0]);
    assert(told_val(x, w, at, a));
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(values[0] == a);
    if let Of::Joined(by) = how {
        lemma_text_made(on, args[1], by@);
        assert(values[1] == told_made(on, args[1]));
    }
    assert(how.reached(a));
    lemma_given(on, how, name, values, args);
    lemma_answer_told(how, x, r, w, at, a);
}

/// A call of one of them, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_list_said(
    me: Lowering,
    table: Table,
    of: Expr,
    how: Of,
    call: (Text, Seq<Expr>),
    x: Val,
    r: Val,
)
    requires
        calls_it(of, call.0, call.1),
        how.names(call.0, call.1),
        how matches Of::Found(p) ==> reads(p@),
        !how.is_guessed(x),
        value_said(me, table, call.1[0], x),
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && how.reached(a) ==> worth(
                w,
                r.term,
                at,
                given_as(r.kind, how.gives(a)).v,
            ),
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(x),
        r.whole_of is None,
        r.check.says() == how.checks(),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(made_of);
    hide(given_as);
    let (name, args) = call;
    let cols = table.layout(me.elements());
    lemma_no_other(how, name, args);
    if told_covered(cols, of) {
        assert(args.len() > 0);
        lemma_argument_taken(cols, of, name, args, 0);
        lemma_call_known(cols, of, how, name, args);
        lemma_call_checked(of, how, name, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, name, args)),
        ) && !(made_of(on, name, args).ty is Bool) by {
            lemma_list_row(me, table, of, how, call, x, r, on, w, at);
        }
    }
    lemma_call_said(me, table, of, name, args, r);
}

// ---- `mvjoin` by what is computed
/// What the functions of lists give of it.
#[verifier::spinoff_prover]
proof fn lemma_joined_among(name: Text, a: Meant, b: Meant, written: Seq<Expr>)
    requires
        name == "mvjoin"@,
        written.len() == 2,
    ensures
        calls::lists::given(name, seq![a, b], written) == Some(join(a, b)),
{
    hide(count);
    hide(element);
    hide(join);
    hide(in_order);
    hide(once_each);
    hide(reads);
    hide(beyond_ascii_case);
    hide(calls::lists::zipped);
    hide(calls::lists::splits);
    hide(first_found);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvappend" "mvzip" "split"];
}

/// What the meaning gives of it.
#[verifier::spinoff_prover]
proof fn lemma_joined_given(on: On, name: Text, a: Meant, b: Meant, written: Seq<Expr>)
    requires
        name == "mvjoin"@,
        written.len() == 2,
    ensures
        call_made(on, name, seq![a, b], written) == join(a, b),
{
    hide(chosen);
    hide(join);
    hide(calls::lists::given);
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    reveal(calls::given);
    lemma_no_other(Of::Count, name, written);
    lemma_joined_among(name, a, b, written);
}

/// What is known of it.
#[verifier::spinoff_prover]
proof fn lemma_joined_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvjoin"@, args),
        args.len() == 2,
    ensures
        ({
            let first = told_known(cols, args[0]);
            told_known(cols, of) == column(
                if first.list {
                    text_if(first.kind is Str)
                } else {
                    first.kind
                },
                false,
            )
        }),
{
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in" "split"
        "mvzip" "mvdedup" "mvsort" "mvindex" "min" "max" "mvappend" "mvfilter" "mvmap" "if" "case"
        "validate" "coalesce" "ifnull" "nullif"];
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_joined_checked(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvjoin"@, args),
        args.len() == 2,
    ensures
        told_type(of) == Checked::Str,
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "in" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "lower" "upper" "len"
        "substr" "replace" "trim" "ltrim" "rtrim" "urldecode" "md5" "sha1" "sha256" "sha512"
        "tostring" "strftime" "printf" "mvappend" "mvmap" "mvfilter"];
    reveal(told_type);
    reveal(told_condition);
}

/// Its value at a row.
#[verifier::spinoff_prover]
proof fn lemma_joined_row(x: Val, y: Val, r: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_val(x, w, at, a),
        told_val(y, w, at, b),
        plainly(r.term.formal()),
        worth(w, r.term, at, given_as(r.kind, join(a, b)).v),
        r.kind == Of::Joined("").holds(x.kind, x.list),
        r.list == false,
        r.types == Of::Joined("").may_be(x),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, join(a, b))),
        !(join(a, b).ty is Bool),
{
    let how = Of::Joined("");
    let made = join(a, b);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    lemma_values(y, w, at, b);
    reveal_strlit("");
    if text_given(b) is None {
        assert(made == (Meant { v: Value::Missing, ty: Ty::Str }));
    } else if a.v is List {
        assert(made.v is Str && made.ty is Str);
    } else {
        reveal(Of::gives);
        assert(made == how.gives(a)) by {
            assert(text_given(Meant { v: Value::Str(""@), ty: Ty::Str }) == Some(""@));
        }
        lemma_answer_told(how, x, r, w, at, a);
    }
}

/// Such a call, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_by_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    y: Val,
    r: Val,
)
    requires
        calls_it(of, "mvjoin"@, args),
        args.len() == 2,
        value_said(me, table, args[0], x),
        value_said(me, table, args[1], y),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_val(x, w, at, a) && #[trigger] told_val(y, w, at, b) ==> worth(
                w,
                r.term,
                at,
                given_as(r.kind, join(a, b)).v,
            ),
        r.kind == Of::Joined("").holds(x.kind, x.list),
        r.list == false,
        r.types == Of::Joined("").may_be(x),
        r.whole_of is None,
        r.check.says() == Checked::Str,
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(join);
    hide(made_of);
    hide(given_as);
    hide(super::held_by);
    hide(super::sides::typed);
    let cols = table.layout(me.elements());
    letters!["mvjoin" "mvfilter" "mvmap"];
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "mvjoin"@, args, 0);
        lemma_argument_taken(cols, of, "mvjoin"@, args, 1);
        lemma_joined_known(cols, of, args);
        lemma_joined_checked(of, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, "mvjoin"@, args)),
        ) && !(made_of(on, "mvjoin"@, args).ty is Bool) by {
            lemma_reach_part(on, of, 0);
            lemma_reach_part(on, of, 1);
            let a = told_made(on, args[0]);
            let b = told_made(on, args[1]);
            assert(told_val(x, w, at, a));
            assert(told_val(y, w, at, b));
            assert(values_of(on, args) =~= seq![a, b]);
            lemma_joined_given(on, "mvjoin"@, a, b, args);
            assert(made_of(on, "mvjoin"@, args) == join(a, b)) by {
                reveal(made_of);
            }
            lemma_joined_row(x, y, r, w, at, a, b);
        }
    }
    lemma_call_said(me, table, of, "mvjoin"@, args, r);
}

// ---- `mvappend`
/// Whether a call puts values one after another.
pub(in crate::spl) open spec fn is_appended(name: Text, args: Seq<Expr>) -> bool {
    name == "mvappend"@ && args.len() >= 2
}

/// The values of a call's arguments.
pub(in crate::spl) open spec fn values_of(on: On, args: Seq<Expr>) -> Seq<Meant> {
    args.map_values(|e: Expr| told_made(on, e))
}

/// What the meaning gives of it.
#[verifier::spinoff_prover]
proof fn lemma_append_given(on: On, args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == written.len(),
        args.len() >= 2,
    ensures
        call_made(on, "mvappend"@, args, written) == many(all_values(args), Ty::Str),
        "mvappend"@ != "mvfilter"@ && "mvappend"@ != "mvmap"@,
{
    hide(all_values);
    hide(calls::lists::splits);
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "mvappend" "mvzip" "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull"
        "null" "true" "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1" "sha256"
        "sha512" "substr" "tostring" "trim" "upper" "urldecode"];
}

/// What is known of it.
#[verifier::spinoff_prover]
proof fn lemma_append_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvappend"@, args),
    ensures
        told_known(cols, of) == column(Kind::Text, true),
{
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in" "split"
        "mvzip" "mvdedup" "mvsort" "mvindex" "min" "max" "mvappend" "mvfilter" "mvmap" "if" "case"
        "validate" "coalesce" "ifnull" "nullif"];
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_append_checked(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvappend"@, args),
    ensures
        told_type(of) == Checked::Str,
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "in" "mvappend"];
    reveal(told_type);
    reveal(told_condition);
}

/// The values of one argument, those that are there.
#[verifier::spinoff_prover]
proof fn lemma_one_appended(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        present(listed(side(a))) == items(a).map_values(|x: Value| plain(x)),
        forall|i: int| 0 <= i < items(a).len() ==> of_a_list(plain(#[trigger] items(a)[i])),
{
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    let own = items(a).map_values(|x: Value| plain(x));
    if a.v is Missing {
        assert(listed(side(a)) =~= seq![Value::Missing]);
        lemma_one_present(Value::Missing);
        assert(own =~= Seq::<Value>::empty());
    } else {
        assert forall|i: int| 0 <= i < items(a).len() implies of_a_list(
            plain(#[trigger] items(a)[i]),
        ) && listed(side(a))[i] == own[i] by {
            if a.v is List {
                assert(of_a_list(listed(a.v)[i]));
            } else {
                assert(items(a)[i] == a.v);
                super::sides::lemma_types(x, w, at, a);
            }
        }
        assert(listed(side(a)) =~= own);
        assert forall|i: int| 0 <= i < own.len() implies !(#[trigger] own[i] is Missing) by {
            assert(of_a_list(plain(items(a)[i])));
        }
        lemma_all_present(own);
    }
}

/// The values of all of them.
#[verifier::spinoff_prover]
proof fn lemma_all_appended(of: Seq<Val>, w: World, at: Scope, a: Seq<Meant>)
    requires
        told_vals(of, w, at, a),
    ensures
        in_a_row(a.map_values(|a: Meant| side(a))) == all_values(a),
        forall|i: int| 0 <= i < all_values(a).len() ==> of_a_list(#[trigger] all_values(a)[i]),
    decreases a.len(),
{
    let sides = a.map_values(|a: Meant| side(a));
    let lists = sides.map_values(|v: Value| listed(v));
    if a.len() == 0 {
        assert(lists.flatten() =~= Seq::<Value>::empty());
        lemma_all_present(lists.flatten());
    } else {
        assert(told_val(of[0], w, at, a[0]));
        lemma_one_appended(of[0], w, at, a[0]);
        let rest = a.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies told_val(
            #[trigger] of.skip(1)[i],
            w,
            at,
            rest[i],
        ) by {
            assert(told_val(of[i + 1], w, at, a[i + 1]));
        }
        lemma_all_appended(of.skip(1), w, at, rest);
        let others = rest.map_values(|a: Meant| side(a)).map_values(|v: Value| listed(v));
        assert(lists.drop_first() =~= others);
        assert(lists.first() == listed(side(a[0])));
        assert(lists.flatten() == lists.first() + others.flatten());
        Seq::filter_distributes_over_add(
            lists.first(),
            others.flatten(),
            |v: Value| !(v is Missing),
        );
        let own = items(a[0]).map_values(|x: Value| plain(x));
        assert forall|i: int| 0 <= i < all_values(a).len() implies of_a_list(
            #[trigger] all_values(a)[i],
        ) by {
            if i < own.len() {
                assert(all_values(a)[i] == own[i]);
                assert(of_a_list(plain(items(a[0])[i])));
            } else {
                assert(all_values(a)[i] == all_values(rest)[i - own.len()]);
            }
        }
    }
}

/// What the term of it is worth, and that its column holds that.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_append_worth(of: Seq<Val>, w: World, at: Scope, a: Seq<Meant>)
    requires
        told_vals(of, w, at, a),
    ensures
        ({
            let v = Value::List(in_a_row(a.map_values(|a: Meant| side(a))));
            &&& super::listed::is_flat(v)
            &&& shaped(v) == many(all_values(a), Ty::Str).v
        }),
        all_values(a).len() <= i64::MAX ==> ({
            let v = many(all_values(a), Ty::Str).v;
            &&& super::sides::typed(many(all_values(a), Ty::Str))
            &&& super::held_by(Kind::Text, true, v)
            &&& as_known(Kind::Text, v) == v
        }),
{
    lemma_all_appended(of, w, at, a);
    let all = all_values(a);
    let v = many(all, Ty::Str).v;
    if all.len() == 1 {
        assert(of_a_list(all[0]));
        assert(listed(v) =~= seq![v]);
    } else if all.len() > 1 {
        assert(v == Value::List(all));
    }
}

/// `mvappend`, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_append_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    vals: Seq<Val>,
    r: Val,
)
    requires
        calls_it(of, "mvappend"@, args),
        args.len() >= 2,
        vals.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> value_said(me, table, args[i], #[trigger] vals[i]),
        r == (Val {
            types: Types { field: false, num: false, text: true },
            list: true,
            whole: r.whole,
            check: super::Check::Str,
            whole_of: None,
            kind: Kind::Text,
            term: r.term,
        }),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Seq<Meant>| #[trigger]
            told_vals(vals, w, at, a) ==> worth(w, r.term, at, many(all_values(a), Ty::Str).v),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(all_values);
    hide(many);
    hide(super::held_by);
    hide(super::sides::typed);
    let cols = table.layout(me.elements());
    letters!["mvappend" "mvfilter" "mvmap"];
    if told_covered(cols, of) {
        lemma_append_known(cols, of, args);
        lemma_append_checked(of, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, "mvappend"@, args)),
        ) && !(made_of(on, "mvappend"@, args).ty is Bool) by {
            let a = values_of(on, args);
            assert forall|i: int| 0 <= i < vals.len() implies told_val(
                #[trigger] vals[i],
                w,
                at,
                a[i],
            ) by {
                lemma_argument_taken(cols, of, "mvappend"@, args, i);
                lemma_reach_part(on, of, i);
                assert(value_said(me, table, args[i], vals[i]));
            }
            assert(told_vals(vals, w, at, a));
            lemma_append_given(on, a, args);
            lemma_append_worth(vals, w, at, a);
            lemma_reach_list(on, of);
            assert(many(all_values(a), Ty::Str).ty == Ty::Str) by {
                reveal(many);
            }
        }
    }
    lemma_call_said(me, table, of, "mvappend"@, args, r);
}

} // verus!
