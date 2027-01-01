//! What `now()`, `relative_time` and `strptime` give.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken, lemma_call_is};
#[cfg(verus_keep_ghost)]
use super::listed_said::{given_as, known_as, lemma_call_said, lemma_values, made_of};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, lemma_reach_times, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::{args_give, is_settled, lemma_box_value, lemma_text_made};
#[cfg(verus_keep_ghost)]
use super::sides::{of_a_list, side};
#[cfg(verus_keep_ghost)]
use super::timed_said::{reads_alike, time_held, time_read};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, made_said, told_condition, told_covered, told_known, told_made,
    told_type, told_val, types_of, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Boxed, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::{instant, modified, shifted, snaps};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, several};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::terms::{
    Unit, moved, nanos, relative, run, seconds_off, snapped, to_second, unit, whole_run,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, argument, boxed, call_made, chosen, written_text};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, is_of, is_time, zone_of};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::spl::times::{held, lemma_no_unit};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- A modifier
/// Offsets and snaps that `relative_time` reads as the words of the window do: no month and no
/// year in an offset, less than 2^31 seconds in one of seconds, and a snap by one of the names
/// that it takes. `2147483648` seconds and more are fewer to the window.
pub(in crate::spl) open spec fn reads_same(s: Text) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == '+' || s[0] == '-' {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = run(body.skip(digits)) as int;
        let rest = body.skip(digits + length);
        &&& unit(body.skip(digits).take(length)) matches Some(by) && !(by is Months) && (by
            == Unit::Fixed(nanos()) ==> many < 0x8000_0000)
        &&& rest.len() < s.len() && reads_same(rest)
    } else if s[0] == '@' {
        let body = s.skip(1);
        let length = run(body) as int;
        let rest = body.skip(length);
        &&& snaps(body.take(length))
        &&& rest.len() < s.len() && reads_same(rest)
    } else {
        false
    }
}

/// Where such a modifier gives a time it is the one that a word of the window gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_modified(on: On, s: Text, at: int)
    requires
        reads_same(s),
        modified(on, s, at) is Some,
    ensures
        relative(on, s, at) == modified(on, s, at),
    decreases s.len(),
{
    hide(moved);
    hide(snapped);
    hide(unit);
    hide(snaps);
    hide(digits_value);
    if s.len() > 0 {
        let body = s.skip(1);
        if s[0] == '+' || s[0] == '-' {
            let digits = leading(body) as int;
            let many: int = if digits == 0 {
                1
            } else {
                digits_value(body.take(digits)) as int
            };
            let length = run(body.skip(digits)) as int;
            let by = unit(body.skip(digits).take(length))->0;
            let rest = body.skip(digits + length);
            assert(-1 * many == -many) by (nonlinear_arith);
            assert(1 * many == many) by (nonlinear_arith);
            let signed = if s[0] == '-' {
                -many
            } else {
                many
            };
            assert(moved(on, at, by, signed) is Some);
            lemma_modified(on, rest, moved(on, at, by, signed)->0);
        } else {
            let length = run(body) as int;
            let name = body.take(length);
            lemma_modified(on, body.skip(length), snapped(zone_of(on), at, name)->0);
        }
    }
}

/// It is no number of seconds alone.
proof fn lemma_no_seconds(s: Text)
    requires
        reads_same(s),
    ensures
        seconds_off(s) is None,
{
    if seconds_off(s) is Some {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let tail = body.skip(digits);
        assert(tail =~= Seq::empty());
        assert(run(tail) == 0);
        assert(tail.take(0) =~= Seq::empty());
        lemma_no_unit();
    }
}

// ---- Which calls
/// Whether a call is `relative_time` with such a modifier.
pub(in crate::spl) open spec fn is_moved(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "relative_time"@ && args.len() == 2
    &&& written_text(args[1]) matches Some(modifier) && modifier.len() > 0 && reads_same(modifier)
}

/// Whether a call is `now()`.
pub(in crate::spl) open spec fn is_now(name: Text, args: Seq<Expr>) -> bool {
    name == "now"@ && args.len() == 0
}

/// 2^31 seconds, from which on Splunk's times stop.
pub(in crate::spl) open spec fn last_time() -> int {
    0x8000_0000 * nanos()
}

/// Whether what `relative_time` is given is nothing or one value whose time a module reads as
/// Splunk does, from before 2038, and each time on the way is one that a module holds, to one
/// from 1970 to 2038.
#[verifier::opaque]
pub(in crate::spl) open spec fn moves_alike(on: On, a: Meant, modifier: Text) -> bool {
    &&& !several(a) && time_held(a)
    &&& !gone(a) ==> (instant(a) matches Some(Some(at)) ==> {
        &&& at < last_time()
        &&& held(on, modifier, to_second(at))
        &&& modified(on, modifier, to_second(at)) matches Some(to) && 0 <= to < last_time()
    })
}

/// What is asked of a row by a call of one of these: of `now()` that the run starts at a whole
/// second that a module holds.
pub(in crate::spl) open spec fn times_held(on: On, name: Text, args: Seq<Expr>) -> bool {
    &&& is_now(name, args) ==> whole_run(on) && fits(on.now)
    &&& is_moved(name, args) ==> moves_alike(on, told_made(on, args[0]), written_text(args[1])->0)
}

/// What `relative_time` gives in a module.
pub(super) open spec fn moved_to(on: On, a: Meant, modifier: Text) -> Value {
    match time_read(a.v) {
        Value::Time(at) if !gone(a) => Value::Time(relative(on, modifier, to_second(at))->0),
        _ => Value::Missing,
    }
}

/// It is what the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_shifted(on: On, x: Val, w: World, at: Scope, a: Meant, modifier: Text)
    requires
        told_val(x, w, at, a),
        moves_alike(on, a, modifier),
        reads_same(modifier),
        modifier.len() > 0,
    ensures
        shifted(on, a, modifier) == Some(Meant { v: moved_to(on, a, modifier), ty: Ty::Num }),
        is_time(moved_to(on, a, modifier)) || moved_to(on, a, modifier) is Missing,
{
    hide(told_val);
    hide(instant);
    hide(time_read);
    hide(modified);
    hide(relative);
    hide(held);
    hide(reads_same);
    hide(seconds_off);
    reveal(moves_alike);
    reveal(time_held);
    if !gone(a) {
        assert(reads_alike(a));
        lemma_no_seconds(modifier);
        if let Some(Some(from)) = instant(a) {
            lemma_modified(on, modifier, to_second(from));
        }
    }
}

/// What the meaning gives of the calls.
#[verifier::spinoff_prover]
proof fn lemma_moved_given(on: On, args: Seq<Meant>, written: Seq<Expr>)
    ensures
        args.len() == 2 && written.len() == 2 && written_text(written[1]) is Some && shifted(
            on,
            args[0],
            written_text(written[1])->0,
        ) is Some ==> call_made(on, "relative_time"@, args, written) == shifted(
            on,
            args[0],
            written_text(written[1])->0,
        )->0,
        args.len() == 0 && written.len() == 0 ==> call_made(on, "now"@, args, written) == (Meant {
            v: Value::Time(to_second(on.now)),
            ty: Ty::Num,
        }),
{
    hide(shifted);
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "mvappend" "mvzip" "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull"
        "null" "true" "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1"
        "sha256" "sha512" "substr" "tostring" "trim" "upper" "urldecode" "strftime"
        "relative_time" "now" "abs" "acos" "asin" "atan" "atan2" "bit_and" "bit_or" "bit_xor"
        "ceil" "ceiling" "cos" "exact" "exp" "floor" "ln" "log" "max" "min" "pi" "pow" "round"
        "sigfig" "sin" "sqrt" "tan" "tonumber" "isbool" "isdouble" "isint" "ismv" "isnum" "isstr"
        "like" "match" "cidrmatch" "in" "searchmatch"];
    assert(chosen("relative_time"@, args) is None);
    assert(chosen("now"@, args) is None);
}

/// What is known of them before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_moved_known(cols: Layout, of: Expr, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        is_now(name, args) || is_moved(name, args),
    ensures
        told_known(cols, of) == column(Kind::Time, false),
        told_type(of) == Checked::Num,
        !told_condition(of),
        name != "mvfilter"@ && name != "mvmap"@,
{
    hide(reads_same);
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
        "min" "max" "null" "printf" "mvappend" "mvmap" "mvfilter" "pow" "exp" "sigfig" "exact"];
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
}

/// What the meaning makes of `now()`.
pub(super) proof fn lemma_now_made(on: On, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "now"@, args),
        args.len() == 0,
    ensures
        told_made(on, of) == (Meant { v: Value::Time(to_second(on.now)), ty: Ty::Num }),
{
    hide(call_made);
    lemma_moved_known(on.cols, of, "now"@, args);
    lemma_call_is(on, of, "now"@, args);
    lemma_moved_given(on, args.map_values(|e: Expr| told_made(on, e)), args);
    assert(known(on.cols, of).kind is Time) by {
        reveal(told_known);
    }
}

/// A time is what a column of times holds.
proof fn lemma_time_told(r: Val, w: World, at: Scope, v: Value)
    requires
        plainly(r.term.formal()),
        worth(w, r.term, at, v),
        is_time(v) || v is Missing,
        r.kind is Time && !r.list,
        r.types == types_of(Kind::Num),
        r.whole_of is None,
    ensures
        told_val(r, w, at, given_as(r.kind, Meant { v, ty: Ty::Num })),
{
    if v is Time {
        assert(listed(v) =~= seq![v]);
        assert(one(v) == v);
    }
}

/// Such a value is what is known of the call.
pub(super) open spec fn is_a_time(r: Val) -> bool {
    &&& plainly(r.term.formal())
    &&& r.kind is Time && !r.list
    &&& r.types == types_of(Kind::Num)
    &&& r.whole_of is None
    &&& r.check.says() == Checked::Num
}

/// `now()` is the time that the run starts at.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_now_said(me: Lowering, table: Table, of: Expr, args: Seq<Expr>, r: Val)
    requires
        calls_it(of, "now"@, args),
        args.len() == 0,
        is_a_time(r),
        forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Time(w.run.now)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(given_as);
    hide(call_made);
    let cols = table.layout(me.elements());
    lemma_moved_known(cols, of, "now"@, args);
    assert(known_as(cols, of, r));
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        given_as(r.kind, made_of(on, "now"@, args)),
    ) && !(made_of(on, "now"@, args).ty is Bool) by {
        lemma_reach_times(on, of);
        assert(whole_run(on));
        lemma_moved_given(on, args.map_values(|e: Expr| told_made(on, e)), args);
        assert(me.timely(on, w));
        assert(worth(w, r.term, at, Value::Time(w.run.now)));
        lemma_time_told(r, w, at, Value::Time(w.run.now));
    }
    lemma_call_said(me, table, of, "now"@, args, r);
}

/// `relative_time` by a term that is worth the time moved is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_moved_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    r: Val,
    modifier: Text,
)
    requires
        calls_it(of, "relative_time"@, args),
        is_moved("relative_time"@, args),
        written_text(args[1]) == Some(modifier),
        value_said(me, table, args[0], x),
        is_a_time(r),
        forall|on: On, w: World, at: Scope|
            #![trigger me.timely(on, w), told_val(x, w, at, told_made(on, args[0]))]
            told_val(x, w, at, told_made(on, args[0])) && moves_alike(
                on,
                told_made(on, args[0]),
                modifier,
            ) && me.timely(on, w) ==> worth(
                w,
                r.term,
                at,
                moved_to(on, told_made(on, args[0]), modifier),
            ),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(given_as);
    hide(call_made);
    hide(told_val);
    hide(reads_same);
    hide(relative);
    hide(time_read);
    let cols = table.layout(me.elements());
    let name = "relative_time"@;
    lemma_moved_known(cols, of, name, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, name, args, 0);
        assert(known_as(cols, of, r));
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, name, args)),
        ) && !(made_of(on, name, args).ty is Bool) by {
            lemma_reach_part(on, of, 0);
            lemma_reach_times(on, of);
            let a = told_made(on, args[0]);
            assert(told_val(x, w, at, a));
            let values = args.map_values(|e: Expr| told_made(on, e));
            assert(values[0] == a);
            assert(moves_alike(on, a, modifier));
            lemma_shifted(on, x, w, at, a, modifier);
            lemma_moved_given(on, values, args);
            assert(me.timely(on, w));
            let v = moved_to(on, a, modifier);
            assert(worth(w, r.term, at, v));
            lemma_time_told(r, w, at, v);
        }
    }
    lemma_call_said(me, table, of, name, args, r);
}

// ---- `strptime`
/// Whether a call is `strptime` by a format that is written.
pub(in crate::spl) open spec fn is_parsed(name: Text, args: Seq<Expr>) -> bool {
    name == "strptime"@ && args.len() == 2 && args[1].says is Text
}

/// It is Splunk's to say.
#[verifier::spinoff_prover]
proof fn lemma_parsed_given(on: On, args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == 2,
    ensures
        call_made(on, "strptime"@, args, written) == boxed(
            on,
            "strptime"@,
            args.map_values(|a: Meant| argument(a)),
            false,
        ),
{
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "mvappend" "mvzip" "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull"
        "null" "true" "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1"
        "sha256" "sha512" "substr" "tostring" "trim" "upper" "urldecode" "strftime" "strptime"
        "relative_time" "now" "abs" "acos" "asin" "atan" "atan2" "bit_and" "bit_or" "bit_xor"
        "ceil" "ceiling" "cos" "exact" "exp" "floor" "ln" "log" "max" "min" "pi" "pow" "round"
        "sigfig" "sin" "sqrt" "tan" "tonumber" "isbool" "isdouble" "isint" "ismv" "isnum" "isstr"
        "like" "match" "cidrmatch" "in" "searchmatch" "isarray" "isjson" "ismap" "isobject"
        "isvector" "json_valid"];
    assert(chosen("strptime"@, args) is None);
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_parsed_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "strptime"@, args),
        args.len() == 2,
    ensures
        told_known(cols, of) == column(Kind::Text, true),
        told_type(of) == Checked::Num,
        !told_condition(of),
        "strptime"@ != "mvfilter"@ && "strptime"@ != "mvmap"@,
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
        "substr" "strftime" "strptime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim"
        "in" "split" "mvzip" "mvdedup" "mvsort" "mvindex" "if" "case" "validate" "coalesce"
        "ifnull" "nullif" "min" "max" "null" "printf" "mvappend" "mvmap" "mvfilter" "pow" "exp"
        "sigfig" "exact" "isbool" "isdouble" "ismv" "isarray" "isjson" "ismap" "isobject"
        "isvector" "json_valid"];
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
}

/// A box of the value and the format is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_parsed_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    r: Val,
    asks: Boxed,
    format: Text,
)
    requires
        calls_it(of, "strptime"@, args),
        args.len() == 2,
        written_text(args[1]) == Some(format),
        value_said(me, table, args[0], x),
        is_settled(asks),
        asks.name@ == "strptime"@,
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) ==> args_give(
                w,
                asks.args@,
                at,
                seq![side(a), Value::Str(format)],
            ),
        plainly(r.term.formal()),
        r.kind is Text && r.list && r.types.field && r.whole_of is None,
        r.check.says() == Checked::Num,
        forall|t: means::Term| #[trigger]
            says_term(r.term.formal(), t) ==> (t matches means::Term::Opaque(call) && box_says(
                asks,
                call,
            )),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(call_made);
    hide(told_val);
    let cols = table.layout(me.elements());
    let name = "strptime"@;
    lemma_parsed_known(cols, of, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, name, args, 0);
        assert(known_as(cols, of, r));
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, name, args)),
        ) && !(made_of(on, name, args).ty is Bool) by {
            lemma_reach_part(on, of, 0);
            let a = told_made(on, args[0]);
            assert(told_val(x, w, at, a));
            let values = args.map_values(|e: Expr| told_made(on, e));
            assert(values[0] == a);
            lemma_text_made(on, args[1], format);
            assert(values[1] == told_made(on, args[1]));
            lemma_parsed_given(on, values, args);
            let given = seq![side(a), Value::Str(format)];
            assert(values.map_values(|a: Meant| argument(a)) =~= given);
            lemma_box_value(on, w, at, r, asks, given);
            let made = boxed(on, name, given, false);
            lemma_no_time_in(r, w, at, made);
        }
    }
    lemma_call_said(me, table, of, name, args, r);
}

/// What a column of texts holds is what Splunk has.
proof fn lemma_no_time_in(r: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(r, w, at, a),
        r.kind is Text,
    ensures
        given_as(r.kind, a) == a,
{
    if let Value::List(all) = a.v {
        assert forall|i: int| 0 <= i < all.len() implies crate::spl::meaning::plain(
            #[trigger] all[i],
        ) == all[i] by {
            assert(of_a_list(all[i]));
        }
        assert(all.map_values(|v: Value| crate::spl::meaning::plain(v)) =~= all);
    } else if !(a.v is Missing) {
        assert(is_of(r.kind, listed(a.v)[0]));
    }
}

} // verus!
