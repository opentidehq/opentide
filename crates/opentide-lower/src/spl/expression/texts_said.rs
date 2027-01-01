//! What a call of a function of texts gives when its argument is what the meaning says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{
    calls_it, is_proved_call, lemma_argument_taken, lemma_call_is, lemma_held_settled,
};
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, of_a_list, side};
#[cfg(verus_keep_ghost)]
use super::text_calls::How;
#[cfg(verus_keep_ghost)]
use super::texted::{
    cut_at, in_case_of, in_order, is_digest, lemma_chars, per_each, piece_of, text_at,
};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, compare_holds, made_said, told_condition, told_covered, told_known,
    told_made, told_type, told_val, types_of, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_has_text, per_text, together};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::{
    as_string, cased, digest, in_case, length_of, substring, trimmed,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{items, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, call_type, column, function_column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_text_of, call_made, chosen, written_text, written_whole};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, length};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{arithmetic, int_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, TextUnit};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What is written
/// The whole number that is written as a place or a length, where a module holds it and its
/// opposite.
pub(in crate::spl) open spec fn place_written(of: Expr) -> Option<int> {
    match written_whole(of) {
        Some(n) if fits(n) && fits(-n) => Some(n),
        _ => None,
    }
}

/// The digest of this name.
pub(in crate::spl) open spec fn digest_named(name: Text) -> Algorithm {
    if name == "md5"@ {
        Algorithm::Md5
    } else if name == "sha1"@ {
        Algorithm::Sha1
    } else if name == "sha256"@ {
        Algorithm::Sha256
    } else {
        Algorithm::Sha512
    }
}

/// Whether it is one of them.
pub(in crate::spl) open spec fn names_digest(name: Text) -> bool {
    name == "md5"@ || name == "sha1"@ || name == "sha256"@ || name == "sha512"@
}

/// Whether it cuts the ends of a text.
pub(in crate::spl) open spec fn names_trim(name: Text) -> bool {
    name == "trim"@ || name == "ltrim"@ || name == "rtrim"@
}

/// The functions of texts that are proved, but for `tostring`.
pub(in crate::spl) open spec fn is_text_call(name: Text, args: Seq<Expr>) -> bool {
    ||| (name == "len"@ || name == "length"@ || name == "lower"@ || name == "upper"@
        || names_digest(name) || names_trim(name)) && args.len() == 1
    ||| names_trim(name) && args.len() == 2 && args[1].says is Text
    ||| name == "substr"@ && args.len() == 2 && place_written(args[1]) is Some
    ||| name == "substr"@ && args.len() == 3 && place_written(args[1]) is Some && place_written(
        args[2],
    ) is Some
}

/// `tostring` of what is no condition.
pub(in crate::spl) open spec fn is_shown(name: Text, args: Seq<Expr>) -> bool {
    name == "tostring"@ && args.len() == 1 && !told_condition(args[0])
}

/// Of the proved calls of `tostring`, none is of a condition.
pub(super) proof fn lemma_only_shown(args: Seq<Expr>)
    requires
        is_proved_call("tostring"@, args),
    ensures
        is_shown("tostring"@, args),
{
    letters!["tostring" "isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate"
        "coalesce" "ifnull" "null" "true" "false" "len" "length" "lower" "upper" "md5" "sha1"
        "sha256" "sha512" "trim" "ltrim" "rtrim" "substr" "mvcount" "mvindex" "mvjoin" "mvsort"
        "mvdedup" "mvfind" "mvappend"];
}

impl How<'_> {
    /// Whether a call is one of it.
    pub(super) open spec fn names(self, name: Text, args: Seq<Expr>) -> bool {
        match self {
            How::Length => (name == "len"@ || name == "length"@) && args.len() == 1,
            How::Letters(upper) => name == (if upper {
                "upper"@
            } else {
                "lower"@
            }) && args.len() == 1,
            How::Digest(of) => names_digest(name) && of@ == name && args.len() == 1,
            How::Ends(start, end, chars) => {
                &&& names_trim(name)
                &&& start == (name != "rtrim"@)
                &&& end == (name != "ltrim"@)
                &&& (args.len() == 1 && chars@ == " \t"@) || (args.len() == 2 && written_text(
                    args[1],
                ) == Some(chars@))
            },
            How::Part(start, many) => {
                &&& name == "substr"@
                &&& args.len() == if many is Some {
                    3nat
                } else {
                    2nat
                }
                &&& place_written(args[1]) == Some(start as int)
                &&& many matches Some(n) ==> place_written(args[2]) == Some(n as int)
            },
            How::Shown => is_shown(name, args),
        }
    }

    /// What the meaning says that it gives, kept apart so that a proof that puts parts
    /// together does not unfold it.
    #[verifier::opaque]
    pub(super) open spec fn gives(self, a: Meant) -> Meant {
        match self {
            How::Length => length_of(a),
            How::Letters(upper) => cased(upper, a),
            How::Digest(of) => digest(digest_named(of@), a),
            How::Ends(start, end, chars) => trimmed(start, end, chars@, a),
            How::Part(start, many) => substring(
                a,
                start as int,
                match many {
                    Some(n) => Some(n as int),
                    None => None,
                },
            ),
            How::Shown => as_string(a),
        }
    }

    /// Whether it is of each value of a list.
    pub(super) open spec fn of_each(self) -> bool {
        self is Letters || self is Ends
    }

    /// The type that Splunk's check finds of it.
    pub(super) open spec fn checks(self) -> Checked {
        if self is Length {
            Checked::Num
        } else {
            Checked::Str
        }
    }

    /// What its column holds.
    pub(super) open spec fn holds(self) -> Kind {
        if self is Length {
            Kind::Num
        } else {
            Kind::Str
        }
    }
}

// ---- What the meaning calls
/// A function of texts chooses nothing.
#[verifier::spinoff_prover]
proof fn lemma_chooses_none(name: Text, args: Seq<Meant>)
    requires
        calls::texts::is_one(name),
    ensures
        chosen(name, args) is None,
{
    letters!["isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true"
        "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1" "sha256" "sha512"
        "substr" "tostring" "trim" "upper" "urldecode"];
}

/// What the meaning gives of a call.
#[verifier::spinoff_prover]
proof fn lemma_given(on: On, how: How, name: Text, args: Seq<Meant>, written: Seq<Expr>)
    requires
        how.names(name, written),
        args.len() == written.len(),
    ensures
        call_made(on, name, args, written) == how.gives(args[0]),
        name != "mvfilter"@,
        name != "mvmap"@,
{
    hide(length_of);
    hide(cased);
    hide(digest);
    hide(trimmed);
    hide(substring);
    hide(as_string);
    hide(chosen);
    hide(calls::texts::replaced);
    hide(calls::texts::url_decoded);
    reveal(How::gives);
    assert(calls::texts::is_one(name));
    lemma_chooses_none(name, args);
    reveal(calls::given);
    letters!["len" "length" "lower" "ltrim" "md5" "rtrim" "sha1" "sha256" "sha512" "substr"
        "tostring" "trim" "upper" "urldecode" "replace" "mvfilter" "mvmap"];
}

/// The name is none of the functions that the meaning tells by themselves.
#[verifier::spinoff_prover]
proof fn lemma_no_other(how: How, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args),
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
{
    letters!["len" "length" "lower" "ltrim" "md5" "rtrim" "sha1" "sha256" "sha512" "substr"
        "tostring" "trim" "upper" "mvfilter" "mvmap" "split" "if" "case" "validate" "coalesce"
        "ifnull" "nullif"];
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_column(how: How, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args),
    ensures
        forall|columns: Seq<Column>, types: Seq<Checked>|
            columns.len() == args.len() ==> #[trigger] function_column(name, columns, types, args)
                == column(how.holds(), how.of_each() && columns[0].list),
{
    hide(crate::spl::meaning::values::typing::picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in"];
}

/// The type that Splunk's check finds of it.
#[verifier::spinoff_prover]
proof fn lemma_type(how: How, name: Text, args: Seq<Expr>)
    requires
        how.names(name, args),
    ensures
        forall|types: Seq<Checked>| #[trigger] call_type(name, types) == how.checks(),
{
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "len" "length" "lower" "ltrim" "md5" "rtrim" "sha1" "sha256" "sha512" "substr" "tostring"
        "trim" "upper" "in"];
}

/// What is known of such a call.
#[verifier::spinoff_prover]
proof fn lemma_call_known(cols: Layout, of: Expr, how: How, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        how.names(name, args),
    ensures
        told_known(cols, of) == column(
            how.holds(),
            how.of_each() && told_known(cols, args[0]).list,
        ),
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
proof fn lemma_call_checked(of: Expr, how: How, name: Text, args: Seq<Expr>)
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
/// The text that a function is given is that of the side.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_text_side(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        in_order(side(a)),
        several(a) == (side(a) is List),
        !several(a) ==> text_given(a) == as_text(side(a)),
        several(a) ==> text_given(a) is None,
        side(a) matches Value::List(all) ==> items(a) == all && of.list && forall|i: int|
            0 <= i < all.len() ==> text_in(#[trigger] all[i]) == text_at(all[i]),
        !(a.ty is Bool),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if let Value::List(all) = a.v {
        assert forall|i: int| 0 <= i < all.len() implies text_in(#[trigger] all[i]) == text_at(
            all[i],
        ) by {
            assert(of_a_list(all[i]));
        }
    } else {
        lemma_has_text(side(a));
    }
}

/// `len`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_length_worth(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        in_64(a),
    ensures
        per_each(false, side(a), |s: Text| int_value(length(s, TextUnit::Char) as int))
            == length_of(a).v,
        length_of(a).ty is Num,
        length_of(a).v is Missing || (length_of(a).v matches Value::Int(n) && fits(n) && n >= 0),
        text_given(a) matches Some(s) ==> length_of(a).v == Value::Int(s.len() as int),
        text_given(a) is None ==> length_of(a).v is Missing,
{
    lemma_text_side(of, w, at, a);
    if let Some(s) = text_given(a) {
        lemma_chars(s);
    }
}

/// `lower` and `upper`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_letters_worth(of: Val, w: World, at: Scope, a: Meant, upper: bool)
    requires
        told_val(of, w, at, a),
    ensures
        per_each(true, side(a), in_case_of(upper)) == cased(upper, a).v,
{
    lemma_text_side(of, w, at, a);
    if let Value::List(all) = side(a) {
        let f = in_case_of(upper);
        assert(all.map_values(|x: Value| f(text_at(x))) =~= all.map_values(
            |x: Value| Value::Str(in_case(upper, text_in(x))),
        ));
    }
}

/// `trim`, `ltrim` and `rtrim`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_ends_worth(
    of: Val,
    w: World,
    at: Scope,
    a: Meant,
    start: bool,
    end: bool,
    chars: Text,
)
    requires
        told_val(of, w, at, a),
    ensures
        per_each(true, side(a), cut_at(start, end, chars)) == trimmed(start, end, chars, a).v,
{
    reveal(cut_at);
    lemma_text_side(of, w, at, a);
    if let Value::List(all) = side(a) {
        let f = cut_at(start, end, chars);
        assert(all.map_values(|x: Value| f(text_at(x))) =~= all.map_values(
            |x: Value| Value::Str(calls::texts::cut_ends(start, end, chars, text_in(x))),
        ));
    }
}

/// The digests.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_digest_worth(of: Val, w: World, at: Scope, a: Meant, name: Text)
    requires
        told_val(of, w, at, a),
        names_digest(name),
    ensures
        is_digest(name, digest_named(name)),
        per_each(false, side(a), |s: Text| Value::Str(hash(digest_named(name), s))) == digest(
            digest_named(name),
            a,
        ).v,
{
    lemma_text_side(of, w, at, a);
}

/// A power of two is more than nothing.
proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// Two whole numbers stand as they are.
pub(super) proof fn lemma_at_least(a: int, b: int)
    ensures
        compare_holds(
            Sign::Ge,
            Meant { v: Value::Int(a), ty: Ty::Num },
            Meant { v: Value::Int(b), ty: Ty::Num },
        ) == (a >= b),
{
    let scale = two_to(1074);
    lemma_two_to_positive(1074);
    assert(a * scale < b * scale <==> a < b) by (nonlinear_arith)
        requires
            scale > 0,
    ;
    reveal_with_fuel(one, 2);
    assert(keys(key(Value::Int(a)), key(Value::Int(b))) is Before <==> a < b);
}

/// Nothing is at least a number.
pub(super) proof fn lemma_none_at_least(b: int)
    ensures
        !compare_holds(
            Sign::Ge,
            Meant { v: Value::Missing, ty: Ty::Num },
            Meant { v: Value::Int(b), ty: Ty::Num },
        ),
{
}

/// Nothing without a number is nothing.
pub(super) proof fn lemma_none_without(b: int)
    ensures
        arithmetic(
            opentide_semantics::number::Operation::Subtract,
            Value::Missing,
            Value::Int(b),
        ) is Missing,
{
    reveal_with_fuel(one, 2);
}

/// One whole number without another.
pub(super) proof fn lemma_without(a: int, b: int)
    requires
        fits(a - b),
    ensures
        arithmetic(opentide_semantics::number::Operation::Subtract, Value::Int(a), Value::Int(b))
            == Value::Int(a - b),
{
    reveal_with_fuel(one, 2);
}

/// `substr`, from the place that a start is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_worth(
    of: Val,
    w: World,
    at: Scope,
    a: Meant,
    start: int,
    many: Option<i64>,
    s: Text,
)
    requires
        told_val(of, w, at, a),
        text_given(a) == Some(s),
        many matches Some(n) ==> n >= 0,
    ensures
        ({
            let from = if start > 0 {
                start - 1
            } else if start == 0 {
                0
            } else {
                s.len() + start
            };
            let count = match many {
                Some(n) => Some(n as int),
                None => None,
            };
            &&& 0 <= from <= s.len() ==> piece_of(side(a), from, many) == substring(
                a,
                start,
                count,
            ).v
            &&& !(0 <= from <= s.len()) ==> substring(a, start, count).v is Missing
        }),
{
    lemma_text_side(of, w, at, a);
    lemma_chars(s);
    let from = if start > 0 {
        start - 1
    } else if start == 0 {
        0
    } else {
        s.len() + start
    };
    if 0 <= from <= s.len() {
        super::texted::lemma_between(
            s,
            from,
            match many {
                Some(n) => from + n,
                None => s.len() as int,
            },
        );
    }
}

/// The texts of the values of a list.
pub(super) proof fn lemma_texts_of(all: Seq<Value>)
    requires
        forall|i: int| 0 <= i < all.len() ==> of_a_list(#[trigger] all[i]),
    ensures
        all_texts(all) == Some(all.map_values(|x: Value| text_in(x))),
    decreases all.len(),
{
    let of = all.map_values(|x: Value| text_in(x));
    if all.len() > 0 {
        lemma_texts_of(all.drop_last());
        let x = all.last();
        assert(of_a_list(all[all.len() - 1]));
        assert(one(x) == x);
        lemma_has_text(x);
        assert(all.drop_last().map_values(|x: Value| text_in(x)).push(text_in(x)) =~= of);
    } else {
        assert(of =~= Seq::empty());
    }
}

/// `tostring`, by the text of one value or those of a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_shown_worth(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        ({
            let whole = per_text(Value::Str(" "@), |by: Text| together(listed(side(a)), by));
            let single = crate::cast::as_kind(side(a), crate::words::Kind::Str, None);
            &&& (if whole is Missing {
                Value::Str("Null"@)
            } else {
                whole
            }) == as_string(a).v
            &&& !of.list ==> (if single is Missing {
                Value::Str("Null"@)
            } else {
                single
            }) == as_string(a).v
        }),
{
    lemma_text_side(of, w, at, a);
    lemma_side(of, w, at, a);
    let v = side(a);
    if let Value::List(all) = v {
        assert forall|i: int| 0 <= i < all.len() implies of_a_list(#[trigger] all[i]) by {}
        lemma_texts_of(all);
    } else {
        lemma_has_text(v);
        let l = listed(v);
        assert(l =~= seq![v]);
        reveal_with_fuel(all_texts, 2);
        assert(l.drop_last() =~= Seq::empty());
        if let Some(s) = as_text(v) {
            assert(Seq::<Text>::empty().push(s) =~= seq![s]);
        }
    }
}

// ---- What a call is
/// What such a function gives is a value of its column.
#[verifier::spinoff_prover]
proof fn lemma_answer_told(how: How, x: Val, r: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        in_64(a),
        plainly(r.term.formal()),
        worth(w, r.term, at, how.gives(a).v),
        r.kind == how.holds(),
        r.list == (how.of_each() && x.list),
        r.types == types_of(r.kind),
        r.whole_of is None,
    ensures
        told_val(r, w, at, how.gives(a)),
        !(how.gives(a).ty is Bool),
{
    reveal(How::gives);
    lemma_text_side(x, w, at, a);
    let made = how.gives(a);
    if how is Length {
        lemma_length_worth(x, w, at, a);
    }
    if let Value::List(all) = made.v {
        assert(side(a) is List);
        assert(all.len() == items(a).len());
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] is Str by {}
    } else if !(made.v is Missing) {
        assert(listed(made.v) =~= seq![made.v]);
    }
}

/// Its value at a row.
#[verifier::spinoff_prover]
proof fn lemma_text_row(
    me: Lowering,
    table: Table,
    of: Expr,
    how: How,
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
        value_said(me, table, call.1[0], x),
        told_covered(table.layout(me.elements()), call.1[0]),
        asked(me, table, on, w, at),
        told_reach(on, of),
        told_known(table.layout(me.elements()), of).kind == r.kind,
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && in_64(a) ==> worth(w, r.term, at, how.gives(a).v),
        r.kind == how.holds(),
        r.list == (how.of_each() && x.list),
        r.types == types_of(r.kind),
        r.whole_of is None,
    ensures
        told_val(r, w, at, told_made(on, of)),
        !(told_made(on, of).ty is Bool),
{
    hide(crate::spl::meaning::values::settled);
    let (name, args) = call;
    assert(args.len() > 0);
    lemma_reach_part(on, of, 0);
    let a = told_made(on, args[0]);
    assert(told_val(x, w, at, a));
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(values[0] == a);
    lemma_given(on, how, name, values, args);
    lemma_call_is(on, of, name, args);
    let made = how.gives(a);
    lemma_answer_told(how, x, r, w, at, a);
    assert(known(on.cols, of).kind == r.kind) by {
        reveal(told_known);
    }
    lemma_held_settled(on.cols, of, made, r.list);
}

/// A call of one of them, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_text_said(
    me: Lowering,
    table: Table,
    of: Expr,
    how: How,
    call: (Text, Seq<Expr>),
    x: Val,
    r: Val,
)
    requires
        calls_it(of, call.0, call.1),
        how.names(call.0, call.1),
        value_said(me, table, call.1[0], x),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && in_64(a) ==> worth(w, r.term, at, how.gives(a).v),
        r.kind == how.holds(),
        r.list == (how.of_each() && x.list),
        r.types == types_of(r.kind),
        r.whole_of is None,
        r.check.says() == how.checks(),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let (name, args) = call;
    let cols = table.layout(me.elements());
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
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_text_row(me, table, of, how, call, x, r, on, w, at);
        }
    }
}

} // verus!
