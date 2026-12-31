//! What `strftime` gives when its first argument is what the meaning says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::listed::{held_as, is_flat, shaped};
#[cfg(verus_keep_ghost)]
use super::listed_said::{
    given_as, known_as, lemma_call_said, lemma_one_present, lemma_values, made_of,
};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_list, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::of_a_list;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, made_said, told_condition, told_covered, told_known, told_made,
    told_type, told_val, types_of, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::over_each;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::{date_text, date_texts, dated, in_module, instant};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, items, several};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, call_type, column, function_column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, chosen, written_text};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, can_hold, is_of, zone_of};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{format_time, is_format};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The time that a value is
/// The time that a module reads of one value: a time is one, and what reads as a number is so
/// many seconds.
pub(in crate::spl) open spec fn time_read(v: Value) -> Value {
    if v is Time {
        v
    } else if number(v) is Some {
        as_kind(v, crate::words::Kind::Time, Some(1_000_000_000int))
    } else {
        Value::Missing
    }
}

/// Whether that is the time that Splunk reads. It is not of a text such as `+5`, `.5` and
/// `1e3`, which Splunk takes for none, nor of a time further than a module's go.
pub(in crate::spl) open spec fn reads_alike(of: Meant) -> bool {
    &&& number(of.v) matches Some(Value::Int(n)) ==> fits(n)
    &&& instant(of) == Some(
        match time_read(of.v) {
            Value::Time(at) => Some(at),
            _ => None,
        },
    )
}

/// The same of each value of a list.
#[verifier::opaque]
pub(in crate::spl) open spec fn time_held(a: Meant) -> bool {
    if several(a) {
        forall|i: int|
            0 <= i < items(a).len() ==> #[trigger] reads_alike(
                Meant { v: items(a)[i], ty: Ty::Field },
            )
    } else {
        gone(a) || reads_alike(a)
    }
}

/// Whether a value is one that a column of a kind holds beside no other.
pub(in crate::spl) open spec fn is_single(kind: Kind, v: Value) -> bool {
    v is Missing || (is_of(kind, v) && !(v is List) && !(v is Bool) && (number(v) matches Some(
        Value::Int(n),
    ) ==> fits(n)))
}

/// Whether each value of what a column gives is one of its kind.
#[verifier::opaque]
pub(super) open spec fn all_single(kind: Kind, v: Value) -> bool {
    &&& !(v is List) ==> is_single(kind, v) && listed(v) == seq![v]
    &&& !(v is Missing) ==> forall|i: int|
        0 <= i < listed(v).len() ==> is_single(kind, #[trigger] listed(v)[i])
}

/// It is so of what is told.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_single(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        time_held(a),
    ensures
        all_single(x.kind, a.v),
        worth(w, x.term, at, a.v),
        a.v is List ==> x.list,
{
    hide(instant);
    reveal(time_held);
    reveal(all_single);
    lemma_values(x, w, at, a);
    if !(a.v is Missing) {
        assert forall|i: int| 0 <= i < listed(a.v).len() implies is_single(
            x.kind,
            #[trigger] listed(a.v)[i],
        ) by {
            assert(is_of(x.kind, listed(a.v)[i]));
            if a.v is List {
                assert(of_a_list(a.v->List_0[i]));
                assert(reads_alike(Meant { v: items(a)[i], ty: Ty::Field }));
            } else {
                assert(reads_alike(a));
            }
        }
        if !(a.v is List) {
            assert(listed(a.v)[0] == a.v);
        }
    }
}

// ---- `strftime`
/// Whether a call is one with a format that a module has.
pub(in crate::spl) open spec fn is_dated(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "strftime"@ && args.len() == 2
    &&& written_text(args[1]) matches Some(format) && format.len() > 0 && is_format(
        in_module(format),
    )
}

/// The text of the time that a value is.
pub(super) open spec fn date_of(zone: Text, format: Text, v: Value) -> Value {
    match time_read(v) {
        Value::Time(at) => Value::Str(format_time(format, zone, at)),
        _ => Value::Missing,
    }
}

/// The same as a function of values.
pub(super) open spec fn dates(zone: Text, format: Text) -> spec_fn(Value) -> Value {
    |v: Value| date_of(zone, format, v)
}

/// What `strftime` gives in a module.
pub(super) open spec fn date_made(zone: Text, format: Text, v: Value) -> Value {
    if v is List {
        shaped(over_each(v, dates(zone, format)))
    } else {
        date_of(zone, format, v)
    }
}

/// The texts of those that are times are those that a module keeps.
proof fn lemma_texts_kept(on: On, values: Seq<Value>, format: Text)
    requires
        forall|i: int|
            0 <= i < values.len() ==> reads_alike(Meant { v: #[trigger] values[i], ty: Ty::Field }),
    ensures
        date_texts(on, values, format) == present(values.map_values(dates(zone_of(on), format))),
    decreases values.len(),
{
    let f = dates(zone_of(on), format);
    let made = values.map_values(f);
    if values.len() > 0 {
        let rest = values.skip(1);
        assert(reads_alike(Meant { v: values[0], ty: Ty::Field }));
        assert forall|i: int| 0 <= i < rest.len() implies reads_alike(
            Meant { v: #[trigger] rest[i], ty: Ty::Field },
        ) by {
            assert(rest[i] == values[i + 1]);
        }
        lemma_texts_kept(on, rest, format);
        assert(rest.map_values(f) =~= made.skip(1));
        assert(made =~= seq![made[0]] + made.skip(1));
        lemma_present_first(made);
        assert(made[0] == f(values[0]));
        assert(date_text(on, Meant { v: values[0], ty: Ty::Field }, format) == match made[0] {
            Value::Missing => None,
            v => Some(v),
        });
    } else {
        reveal(Seq::filter);
        assert(present(made) =~= Seq::<Value>::empty());
    }
}

/// What is there of some values, from the first on.
proof fn lemma_present_first(of: Seq<Value>)
    requires
        of.len() > 0,
    ensures
        present(of) == (if of[0] is Missing {
            Seq::empty()
        } else {
            seq![of[0]]
        }) + present(of.skip(1)),
{
    let first = seq![of[0]];
    assert(of =~= first + of.skip(1));
    Seq::filter_distributes_over_add(first, of.skip(1), |v: Value| !(v is Missing));
    lemma_one_present(of[0]);
}

/// None of what is there is nothing, and each comes of a value.
pub(super) proof fn lemma_dates_flat(zone: Text, format: Text, v: Value)
    ensures
        is_flat(over_each(v, dates(zone, format))),
        over_each(v, dates(zone, format)) matches Value::List(all) ==> all.len() <= listed(v).len()
            && forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] is Str,
{
    if !(v is Missing) {
        let made = listed(v).map_values(dates(zone, format));
        assert forall|i: int| 0 <= i < made.len() implies made[i] is Str || made[i] is Missing by {}
        lemma_present_texts(made);
    }
}

proof fn lemma_present_texts(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Str || of[i] is Missing,
    ensures
        present(of).len() <= of.len(),
        forall|i: int| 0 <= i < present(of).len() ==> #[trigger] present(of)[i] is Str,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert forall|i: int|
            0 <= i < of.drop_last().len() implies #[trigger] of.drop_last()[i] is Str
            || of.drop_last()[i] is Missing by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_present_texts(of.drop_last());
        assert(of[of.len() - 1] == of.last());
    }
}

/// It is what the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_dated(on: On, x: Val, w: World, at: Scope, a: Meant, format: Text)
    requires
        told_val(x, w, at, a),
        time_held(a),
        is_format(format),
    ensures
        dated(on, a, format) == Some(Meant { v: date_made(zone_of(on), format, a.v), ty: Ty::Str }),
{
    hide(told_val);
    hide(instant);
    hide(time_read);
    reveal(time_held);
    lemma_values(x, w, at, a);
    let zone = zone_of(on);
    if gone(a) {
        assert(time_read(a.v) == Value::Missing) by {
            reveal(time_read);
        }
    } else if several(a) {
        let values = items(a);
        assert(values == listed(a.v));
        assert forall|i: int| 0 <= i < values.len() implies reads_alike(
            Meant { v: #[trigger] values[i], ty: Ty::Field },
        ) by {
            assert(reads_alike(Meant { v: items(a)[i], ty: Ty::Field }));
        }
        lemma_texts_kept(on, values, format);
        let kept = date_texts(on, values, format);
        assert(over_each(a.v, dates(zone, format)) == Value::List(kept));
        assert(calls::many(kept, Ty::Str).v == held_as(kept));
    } else {
        assert(reads_alike(a));
    }
}

/// What the meaning gives of the call.
#[verifier::spinoff_prover]
proof fn lemma_dated_given(on: On, args: Seq<Meant>, written: Seq<Expr>, format: Text)
    requires
        args.len() == 2 && written.len() == 2,
        written_text(written[1]) == Some(format),
        dated(on, args[0], in_module(format)) is Some,
    ensures
        call_made(on, "strftime"@, args, written) == dated(on, args[0], in_module(format))->0,
        "strftime"@ != "mvfilter"@ && "strftime"@ != "mvmap"@,
{
    hide(dated);
    hide(in_module);
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "mvappend" "mvzip" "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull"
        "null" "true" "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1"
        "sha256" "sha512" "substr" "tostring" "trim" "upper" "urldecode" "strftime"
        "relative_time" "now" "abs" "acos" "asin" "atan" "atan2" "bit_and" "bit_or" "bit_xor"
        "ceil" "ceiling" "cos" "exact" "exp" "floor" "ln" "log" "max" "min" "pi" "pow" "round"
        "sigfig" "sin" "sqrt" "tan" "tonumber" "isbool" "isdouble" "isint" "ismv" "isnum" "isstr"
        "like" "match" "cidrmatch" "in" "searchmatch"];
    assert(chosen("strftime"@, args) is None);
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_dated_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "strftime"@, args),
        args.len() == 2,
        written_text(args[1]) is Some,
    ensures
        told_known(cols, of) == column(Kind::Str, told_known(cols, args[0]).list),
        told_type(of) == Checked::Str,
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in" "split"
        "mvzip" "mvdedup" "mvsort" "mvindex" "if" "case" "validate" "coalesce" "ifnull" "nullif"
        "min" "max" "null" "printf" "mvappend" "mvmap" "mvfilter"];
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
}

/// Texts of times are what a column of them holds.
#[verifier::spinoff_prover]
proof fn lemma_dates_told(r: Val, w: World, at: Scope, zone: Text, format: Text, v: Value)
    requires
        plainly(r.term.formal()),
        worth(w, r.term, at, date_made(zone, format, v)),
        listed(v).len() <= i64::MAX,
        v is List ==> r.list,
        r.kind is Str,
        r.types == types_of(Kind::Str),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, Meant { v: date_made(zone, format, v), ty: Ty::Str })),
{
    hide(date_of);
    let made = date_made(zone, format, v);
    lemma_dates_flat(zone, format, v);
    assert(date_of(zone, format, v) is Str || date_of(zone, format, v) is Missing) by {
        reveal(date_of);
    }
    if let Value::List(all) = made {
        assert(v is List);
        assert forall|i: int| 0 <= i < all.len() implies of_a_list(#[trigger] all[i]) by {}
        assert(all.map_values(|v: Value| crate::spl::meaning::plain(v)) =~= all);
        assert(one(made) == made);
    } else if !(made is Missing) {
        assert(made is Str);
        assert(listed(made) =~= seq![made]);
    }
}

/// Its value at a row.
#[verifier::spinoff_prover]
proof fn lemma_dated_row(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    r: Val,
    format: Text,
    on: On,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, "strftime"@, args),
        args.len() == 2,
        written_text(args[1]) == Some(format),
        is_format(in_module(format)),
        value_said(me, table, args[0], x),
        told_covered(table.layout(me.elements()), args[0]),
        asked(me, table, on, w, at),
        told_reach(on, of),
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && time_held(a) && me.timely(on, w) ==> worth(
                w,
                r.term,
                at,
                date_made(zone_of(on), in_module(format), a.v),
            ),
        r.kind is Str,
        r.list == x.list,
        r.types == types_of(Kind::Str),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, made_of(on, "strftime"@, args))),
        !(made_of(on, "strftime"@, args).ty is Bool),
{
    hide(told_val);
    hide(date_made);
    hide(dated);
    hide(in_module);
    hide(given_as);
    hide(call_made);
    lemma_reach_part(on, of, 0);
    lemma_reach_list(on, of);
    let a = told_made(on, args[0]);
    assert(told_val(x, w, at, a));
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(values[0] == a);
    assert(time_held(a));
    let made = in_module(format);
    let zone = zone_of(on);
    lemma_dated(on, x, w, at, a, made);
    lemma_dated_given(on, values, args, format);
    assert(me.timely(on, w));
    let v = date_made(zone, made, a.v);
    assert(worth(w, r.term, at, v));
    assert((a.v is List ==> x.list) && listed(a.v).len() <= i64::MAX) by {
        lemma_values(x, w, at, a);
    }
    assert(plainly(x.term.formal())) by {
        reveal(told_val);
    }
    lemma_dates_told(r, w, at, zone, made, a.v);
}

/// `strftime` by a term that is worth the texts of the times is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_dated_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    r: Val,
    format: Text,
)
    requires
        calls_it(of, "strftime"@, args),
        args.len() == 2,
        written_text(args[1]) == Some(format),
        is_format(in_module(format)),
        value_said(me, table, args[0], x),
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|on: On, w: World, at: Scope, a: Meant|
            #![trigger told_val(x, w, at, a), me.timely(on, w)]
            told_val(x, w, at, a) && time_held(a) && me.timely(on, w) ==> worth(
                w,
                r.term,
                at,
                date_made(zone_of(on), in_module(format), a.v),
            ),
        r.kind is Str,
        r.list == x.list,
        r.types == types_of(Kind::Str),
        r.whole_of is None,
        r.check.says() == Checked::Str,
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(made_of);
    hide(given_as);
    let cols = table.layout(me.elements());
    letters!["strftime" "mvfilter" "mvmap"];
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "strftime"@, args, 0);
        lemma_dated_known(cols, of, args);
        assert(known_as(cols, of, r));
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, "strftime"@, args)),
        ) && !(made_of(on, "strftime"@, args).ty is Bool) by {
            lemma_dated_row(me, table, of, args, x, r, format, on, w, at);
        }
    }
    lemma_call_said(me, table, of, "strftime"@, args, r);
}

} // verus!
