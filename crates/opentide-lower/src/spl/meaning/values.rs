//! What the expressions of `eval` and `where` mean: what Splunk gives for one, as the
//! module's functions say it. It is written from Splunk 10.6.1's answers (#5244), the
//! profile and Splunk's pages, by authors who had not read the lowering. "Splunk:" in a
//! comment quotes what 10.6.1 answered; `n` is 5, 10, x1 or nothing there, `z` 010, 10
//! or " 7 ", `l` and `m` have several values, and `gone` is never there.
//!
//! What a function gives by the values of its arguments is in [`calls`](super::calls);
//! the operators are in [`operators`], and what is known before there is a row, with
//! what Splunk's type check refuses, in [`typing`].
//!
//! Known differences, which the meaning leaves out:
//! - the digits of the text of a computed number: a number is a double here, and
//!   Splunk's text of it keeps the digits that are written (`2.5*2 . ""` is 5.0 there,
//!   `2.5*2.5 . ""` 6.3, `10.0/3` 3.33). Its value is the double in both: Splunk
//!   compares that (`2.5*2.5=6.25` is true, and after `eval x=2.5*2.5`, `where x=6.25`
//!   keeps the row). Splunk also rounds whole numbers beyond 2^53, and a result beyond
//!   the greatest double is `Infinity` there and nothing here;
//! - a negative zero: Splunk keeps it, and its text is `-0` (`tonumber("-0") . ""`,
//!   `(0*-1) . ""`, `z*1` with `z` of -0); here it is 0. As a number they agree;
//! - the text of what `relative_time` gives: six digits after the point in Splunk
//!   (`relative_time(-5,"+10s")` is 5.000000), the whole seconds here. As a number
//!   they agree;
//! - `replace` cuts characters beyond ASCII into bytes;
//! - a field that holds `Infinity`, `-Infinity` or `NaN` is a number to Splunk in
//!   arithmetic and comparisons, and a text here;
//! - a search that Splunk refuses ([`typing::refused`]): nothing is said of it.
//!
//! Each difference but the last is also listed in #5632 and in `docs/internal/proofs.md`.
//!
//! A part too large for a module is not in the meaning. Splunk computes it as it
//! computes any other; how large a module may be is the lowering's limit, not
//! Splunk's, so a part it cannot write is the lowering's to report (`Lowered::cut`),
//! and what is said here holds where nothing was cut.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::calls;
#[cfg(verus_keep_ghost)]
use super::{Layout, On, field, plain as as_splunk_has, whole_row};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, joined, read_number, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod checks;
pub mod known;
pub mod operators;
pub mod typing;

#[cfg(verus_keep_ghost)]
pub(in crate::spl) use typing::{known, refused};

#[cfg(verus_keep_ghost)]
use operators::{
    among, chained, compared, concatenated, decided, holds, joined_by, negated, nothing, some,
};

verus! {

// ---- A value and its type
/// The type a value has within one expression. Once it is stored, a value is its text.
pub ghost enum Ty {
    /// What a field holds: a number where its text reads as one, and it keeps its text.
    Field,
    /// A number that is written or computed.
    Num,
    /// A text that is written or made: never a number, also where it reads as one.
    Str,
    /// A condition's.
    Bool,
}

/// A value with its type. Of a list the type is that of each value. Nothing is
/// `Value::Missing`.
pub ghost struct Made {
    /// The value.
    pub v: Value,
    /// Its type.
    pub ty: Ty,
}

/// The number a value is where a number is asked for; none for a text that is written
/// or made (Splunk: `abs("5")` is refused), for a condition, for a list and for
/// nothing. A field's text is one as `isnum` says: `+4`, `.5`, `5.` and `1e1` are,
/// ` 7`, `0x1F`, `inf` and `nan` are not. A time is its seconds.
pub open spec fn as_number(of: Made) -> Option<Value> {
    if of.ty is Str || of.ty is Bool {
        None
    } else {
        number(as_splunk_has(of.v))
    }
}

/// The text a value is where a text is asked for: none for a condition, for a list and
/// for nothing. Splunk: `007 . ""` is 7, `_time . ""` is 1767225600.
pub open spec fn as_text_of(of: Made) -> Option<Text> {
    if of.ty is Bool {
        None
    } else {
        as_text(as_splunk_has(of.v))
    }
}

// ---- What is written
/// The text that is written as `"a text"`.
pub(in crate::spl) open spec fn written_text(of: plain::Expr) -> Option<Text> {
    match of.says {
        plain::Says::Text(text) => Some(text@),
        _ => None,
    }
}

/// The whole number that is written as `5`: no point and no power.
pub(in crate::spl) open spec fn digits_written(of: plain::Expr) -> Option<int> {
    match of.says {
        plain::Says::Number(text) => match read_number(text@) {
            Some(Value::Int(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The whole number that is written as `5`, `-5` or `(5)`.
pub(in crate::spl) open spec fn written_whole(of: plain::Expr) -> Option<int> {
    match of.says {
        plain::Says::Minus(inner) => match digits_written(*inner) {
            Some(n) => Some(-n),
            None => None,
        },
        _ => digits_written(of),
    }
}

// ---- Boxes
/// What a box is given for a value: a condition's as true or false, where undecided is
/// false, and any other as Splunk has it.
pub open spec fn argument(of: Made) -> Value {
    if of.ty is Bool {
        Value::Bool(holds(of))
    } else {
        as_splunk_has(of.v)
    }
}

/// The functions that are conditions.
pub open spec fn is_condition(name: Text) -> bool {
    ||| name == "isnull"@
    ||| name == "isnotnull"@
    ||| name == "isnum"@
    ||| name == "isstr"@
    ||| name == "isint"@
    ||| name == "isbool"@
    ||| name == "isarray"@
    ||| name == "isdouble"@
    ||| name == "isjson"@
    ||| name == "ismv"@
    ||| name == "isobject"@
    ||| name == "json_has_key_exact"@
    ||| name == "like"@
    ||| name == "match"@
    ||| name == "cidrmatch"@
    ||| name == "in"@
    ||| name == "searchmatch"@
    ||| name == "true"@
    ||| name == "false"@
}

/// Splunk's own answer: a box, asked by a name and values. A condition's holds where
/// it says true; another has a field's type and may have several values.
pub open spec fn boxed(on: On, name: Text, args: Seq<Value>, condition: bool) -> Made {
    let v = one(answer(on.env, name, args));
    if condition {
        decided(v == Value::Bool(true))
    } else {
        Made { v, ty: Ty::Field }
    }
}

/// What a macro that nobody gave is given: the row, and its own text if it has any.
pub(in crate::spl) open spec fn macro_args(on: On, of: plain::Called) -> Seq<Value> {
    seq![whole_row(on)] + match of.given {
        Some(given) => seq![Value::Str(given@)],
        None => Seq::empty(),
    }
}

/// A macro's name between backticks.
pub(in crate::spl) open spec fn macro_name(of: plain::Called) -> Text {
    "`"@ + of.name@ + "`"@
}

/// Whether a name was read before the place `at`.
pub(in crate::spl) open spec fn read_before(reads: Seq<plain::Read>, at: int) -> bool {
    exists|j: int|
        0 <= j < at && (#[trigger] reads[j] matches plain::Read::Name(first) && (
        reads[at] matches plain::Read::Name(name) && first@ == name@))
}

/// The values of what is read, of the first `n`: a second time the same name is left
/// out, a name in quotes is given as a text with its quotes, and a text as it is.
pub(in crate::spl) open spec fn read_values(on: On, reads: Seq<plain::Read>, n: nat) -> Seq<Value>
    decreases n,
{
    if n == 0 || n > reads.len() {
        Seq::empty()
    } else {
        let before = read_values(on, reads, (n - 1) as nat);
        match reads[n - 1] {
            plain::Read::Name(name) => if read_before(reads, n - 1) {
                before
            } else {
                before.push(as_splunk_has(field(on, name@)))
            },
            plain::Read::Field(name) => before.push(Value::Str("'"@ + name@ + "'"@)),
            plain::Read::Text(text) => before.push(Value::Str(text@)),
        }
    }
}

/// The box of a part that no module says: with more than 200 values, the row alone.
pub(in crate::spl) open spec fn unread_box(on: On, name: Text, reads: Seq<plain::Read>) -> Made {
    let args = read_values(on, reads, reads.len());
    boxed(
        on,
        name,
        if args.len() > 200 {
            seq![whole_row(on)]
        } else {
            args
        },
        false,
    )
}

// ---- Names
/// What follows the first part of a name with points, put to what stands before it: a
/// number where the rest reads as one, else the next field and what follows it. Splunk:
/// `n.2.5` is n and then 2.5, `n.s` n and then s.
pub open spec fn pointed(on: On, so_far: Made, rest: Seq<Text>) -> Made
    decreases rest.len(),
{
    if rest.len() == 0 {
        so_far
    } else {
        match read_number(joined(rest, "."@)) {
            Some(n) => concatenated(so_far, Made { v: n, ty: Ty::Num }),
            None => pointed(
                on,
                concatenated(so_far, Made { v: field(on, rest[0]), ty: Ty::Field }),
                rest.skip(1),
            ),
        }
    }
}

/// A name without quotes: a field, or with points the fields and numbers put together,
/// as `.` does. `true` is a field's name too (Splunk: `true."a"` is nothing).
pub open spec fn name_made(on: On, name: Text) -> Made {
    if !name.contains('.') {
        Made { v: field(on, name), ty: Ty::Field }
    } else {
        let parts = split(name, "."@);
        pointed(on, Made { v: field(on, parts[0]), ty: Ty::Field }, parts.skip(1))
    }
}

// ---- The functions that choose
/// The value of the first pair whose condition is as wanted; nothing without one.
pub open spec fn paired(args: Seq<Made>, wanted: bool) -> Made
    decreases args.len(),
{
    if args.len() < 2 {
        nothing()
    } else if holds(args[0]) == wanted {
        args[1]
    } else {
        paired(args.skip(2), wanted)
    }
}

/// The first value that is there, with its type.
pub open spec fn first_there(args: Seq<Made>) -> Made
    decreases args.len(),
{
    if args.len() == 0 {
        nothing()
    } else if some(args[0].v) {
        args[0]
    } else {
        first_there(args.skip(1))
    }
}

/// `nullif`: nothing where the two are equal as `=` says, else the first. A list and a
/// single value are never equal here (Splunk: `nullif(l,"b")` keeps b, a, b).
pub(in crate::spl) open spec fn unless_equal(a: Made, b: Made) -> Made {
    if compared(plain::Sign::Eq, a, b) == Value::Bool(true) && (one(a.v) is List <==> one(
        b.v,
    ) is List) {
        nothing()
    } else {
        a
    }
}

/// The functions that look into their arguments, where they have as many as they take.
/// Each gives the value it picks with its own type, row by row.
pub(in crate::spl) open spec fn chosen(name: Text, args: Seq<Made>) -> Option<Made> {
    let n = args.len();
    if name == "if"@ && n == 3 {
        Some(
            if holds(args[0]) {
                args[1]
            } else {
                args[2]
            },
        )
    } else if name == "case"@ && n >= 2 && n % 2 == 0 {
        Some(paired(args, true))
    } else if name == "validate"@ && n >= 2 && n % 2 == 0 {
        // "the value of the first that is not true".
        Some(paired(args, false))
    } else if (name == "coalesce"@ || name == "ifnull"@) && n >= 1 {
        Some(first_there(args))
    } else if name == "nullif"@ && n == 2 {
        Some(unless_equal(args[0], args[1]))
    } else if name == "null"@ && n == 0 {
        Some(nothing())
    } else if (name == "true"@ || name == "false"@) && n == 0 {
        Some(decided(name == "true"@))
    } else if (name == "isnull"@ || name == "isnotnull"@) && n == 1 {
        // Splunk: `isnull(n=5)` is true where n is x1 or not there.
        Some(decided(some(args[0].v) == (name == "isnotnull"@)))
    } else {
        None
    }
}

/// A call whose arguments are known: chosen, or what [`calls::given`] says, or a box of
/// the function's name and the values.
pub(in crate::spl) open spec fn call_made(
    on: On,
    name: Text,
    args: Seq<Made>,
    written: Seq<plain::Expr>,
) -> Made {
    match chosen(name, args) {
        Some(made) => made,
        None => match calls::given(on, name, args, written) {
            Some(made) => made,
            None => boxed(on, name, args.map_values(|a: Made| argument(a)), is_condition(name)),
        },
    }
}

// ---- The functions that go through a list
/// Whether an expression reads a field of this name. A macro reads every name.
pub(in crate::spl) open spec fn reads(of: plain::Expr, name: Text) -> bool
    decreases of,
{
    match of.says {
        plain::Says::All(parts) => exists|i: int|
            0 <= i < parts@.len() && reads(#[trigger] parts@[i], name),
        plain::Says::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && reads(#[trigger] parts@[i], name),
        plain::Says::Call(_, parts) => exists|i: int|
            0 <= i < parts@.len() && reads(#[trigger] parts@[i], name),
        plain::Says::Xor(a, b) => reads(*a, name) || reads(*b, name),
        plain::Says::Compare(_, _, a, b) => reads(*a, name) || reads(*b, name),
        plain::Says::Like(a, b) => reads(*a, name) || reads(*b, name),
        plain::Says::Not(a) => reads(*a, name),
        plain::Says::Minus(a) => reads(*a, name),
        plain::Says::Plus(a) => reads(*a, name),
        plain::Says::Among(x, items) => reads(*x, name) || exists|i: int|
            0 <= i < items@.len() && reads(#[trigger] items@[i], name),
        plain::Says::AmongMacro(..) => true,
        plain::Says::Chain(first, rest) => reads(*first, name) || exists|i: int|
            0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, name),
        plain::Says::Name(written) => if written@.contains('.') {
            split(written@, "."@).contains(name) && read_number(name) is None
        } else {
            written@ == name
        },
        plain::Says::Field(written) => written@ == name,
        plain::Says::Number(_) => false,
        plain::Says::Text(_) => false,
        plain::Says::Macro(_) => true,
        plain::Says::Unread(_, parts) => exists|i: int|
            0 <= i < parts@.len() && match #[trigger] parts@[i] {
                plain::Read::Name(read) => read@ == name,
                plain::Read::Field(read) => read@ == name,
                plain::Read::Text(_) => false,
            },
    }
}

/// The one field that a condition reads; none where it reads no or two. Splunk refuses
/// `mvfilter` there.
pub(in crate::spl) open spec fn one_field(of: plain::Expr) -> Option<Text> {
    if exists|name: Text| #[trigger]
        reads(of, name) && forall|other: Text| #[trigger] reads(of, other) ==> other == name {
        Some(
            choose|name: Text| #[trigger]
                reads(of, name) && forall|other: Text| #[trigger]
                    reads(of, other) ==> other == name,
        )
    } else {
        None
    }
}

/// The field that is written as a name: without points, or in quotes.
pub(in crate::spl) open spec fn named(of: plain::Expr) -> Option<Text> {
    match of.says {
        plain::Says::Name(name) if !name@.contains('.') => Some(name@),
        plain::Says::Field(name) => Some(name@),
        _ => None,
    }
}

/// The name a module has for the element of the list looked into now: `it`, then `it1`.
pub open spec fn element_name(on: On) -> Text {
    if on.held.len() == 0 {
        "it"@
    } else {
        "it"@ + decimal(on.held.len())
    }
}

/// What is asked inside `mvmap` and `mvfilter`: the name stands for one value. A name of
/// a list further out reads its whole field again (Splunk:
/// `mvmap(l,mvmap(m,mvcount(l)))` is 3 for each, where l has 3 values).
pub open spec fn inside(on: On, name: Text, value: Value) -> On {
    let element = element_name(on);
    On {
        cols: Layout { elements: Map::<Text, Text>::empty().insert(name, element), ..on.cols },
        held: on.held.insert(element, value),
        ..on
    }
}

/// The values of a field; none where there is no value.
pub open spec fn values_of(on: On, name: Text) -> Seq<Value> {
    let v = field(on, name);
    if some(v) {
        listed(v)
    } else {
        Seq::empty()
    }
}

/// Values as one value: nothing, the one, or the list.
pub open spec fn gathered(items: Seq<Value>) -> Value {
    if items.len() == 0 {
        Value::Missing
    } else if items.len() == 1 {
        items[0]
    } else {
        Value::List(items)
    }
}

/// All values of all answers in one list; an answer that is nothing adds none.
pub open spec fn flattened(answers: Seq<Made>) -> Seq<Value>
    decreases answers.len(),
{
    if answers.len() == 0 {
        Seq::empty()
    } else {
        let last = answers.last().v;
        flattened(answers.drop_last()) + if some(last) {
            listed(last).map_values(|v: Value| as_splunk_has(v))
        } else {
            Seq::empty()
        }
    }
}

/// The type of the first answer that is there.
pub open spec fn first_type(answers: Seq<Made>) -> Ty
    decreases answers.len(),
{
    if answers.len() == 0 {
        Ty::Str
    } else if some(answers[0].v) {
        answers[0].ty
    } else {
        first_type(answers.skip(1))
    }
}

// ---- The meaning
/// What a join or a call gives, by what is known of it. A column that is not known to
/// be of times holds none, so there a time is its seconds: `_time+n` with x1 is a
/// text, and what `coalesce(m,_time)` picks may be one of `m`. This is the one place
/// where a time stops being one.
pub(in crate::spl) open spec fn settled(cols: Layout, of: plain::Expr, made: Made) -> Made {
    if typing::known(cols, of).kind is Time {
        made
    } else {
        Made {
            v: match made.v {
                Value::List(items) => Value::List(items.map_values(|v: Value| as_splunk_has(v))),
                _ => as_splunk_has(made.v),
            },
            ty: made.ty,
        }
    }
}

/// What an expression gives, with its type.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) open spec fn made(on: On, of: plain::Expr) -> Made
    decreases of, 2nat,
{
    match of.says {
        plain::Says::All(parts) => decided(
            forall|i: int| 0 <= i < parts@.len() ==> holds(made(on, #[trigger] parts@[i])),
        ),
        plain::Says::Any(parts) => decided(
            exists|i: int| 0 <= i < parts@.len() && holds(made(on, #[trigger] parts@[i])),
        ),
        // Splunk: "`AND`, `OR`, `XOR`, `NOT` take undecided as false".
        plain::Says::Xor(a, b) => decided(holds(made(on, *a)) != holds(made(on, *b))),
        plain::Says::Not(a) => decided(!holds(made(on, *a))),
        plain::Says::Compare(sign, _, a, b) => Made {
            v: compared(sign, made(on, *a), made(on, *b)),
            ty: Ty::Bool,
        },
        plain::Says::Among(x, _) => Made {
            v: among(made(on, *x), parts_made(on, of)),
            ty: Ty::Bool,
        },
        plain::Says::AmongMacro(x, called) => boxed(
            on,
            macro_name(called),
            seq![argument(made(on, *x))] + macro_args(on, called),
            true,
        ),
        // The same question as `like(a, b)`.
        plain::Says::Like(a, b) => {
            let args = seq![made(on, *a), made(on, *b)];
            match calls::given(on, "like"@, args, seq![*a, *b]) {
                Some(made) => made,
                None => boxed(on, "like"@, args.map_values(|m: Made| argument(m)), true),
            }
        },
        plain::Says::Chain(first, rest) => settled(
            on.cols,
            of,
            chained(
                made(on, *first),
                Seq::new(
                    rest@.len(),
                    |i: int|
                        if 0 <= i < rest@.len() {
                            (rest@[i].0, made(on, rest@[i].1))
                        } else {
                            (plain::Join::Point, nothing())
                        },
                ),
                |join: plain::Join, a: Made, b: Made| joined_by(join, a, b),
            ),
        ),
        plain::Says::Minus(a) => negated(made(on, *a)),
        // Splunk: `+lower(n)` is the text itself, `+l` the list.
        plain::Says::Plus(a) => made(on, *a),
        plain::Says::Call(..) => settled(on.cols, of, call_of(on, of)),
        plain::Says::Name(name) => name_made(on, name@),
        plain::Says::Field(name) => Made { v: field(on, name@), ty: Ty::Field },
        // A number too large for a double is nothing.
        plain::Says::Number(text) => Made {
            v: match read_number(text@) {
                Some(n) => n,
                None => Value::Missing,
            },
            ty: Ty::Num,
        },
        plain::Says::Text(text) => Made { v: Value::Str(text@), ty: Ty::Str },
        plain::Says::Macro(called) => boxed(on, macro_name(called), macro_args(on, called), false),
        plain::Says::Unread(name, parts) => unread_box(on, name@, parts@),
    }
}

/// What a call gives, before [`settled`]: `mvfilter` and `mvmap` look into a list,
/// every other function is given the values of its arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) open spec fn call_of(on: On, of: plain::Expr) -> Made
    decreases of, 1nat,
{
    match of.says {
        plain::Says::Call(name, parts) => {
            if name@ == "mvfilter"@ && parts@.len() == 1 && one_field(parts@[0]) is Some {
                let list = one_field(parts@[0])->0;
                let kept = values_of(on, list).filter(
                    |x: Value| holds(made(inside(on, list, as_splunk_has(x)), parts@[0])),
                );
                Made { v: gathered(kept), ty: Ty::Field }
            } else if name@ == "mvmap"@ && parts@.len() == 2 && named(parts@[0]) is Some {
                let list = named(parts@[0])->0;
                let answers = mapped(on, of, list);
                Made { v: gathered(flattened(answers)), ty: first_type(answers) }
            } else {
                call_made(on, name@, parts_made(on, of), parts@)
            }
        },
        _ => nothing(),
    }
}

/// What the body of `mvmap` gives for each value of the list it goes through.
pub(in crate::spl) open spec fn mapped(on: On, of: plain::Expr, list: Text) -> Seq<Made>
    decreases of, 0nat,
{
    match of.says {
        plain::Says::Call(_, parts) => {
            let items = values_of(on, list);
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() && parts@.len() == 2 {
                        made(inside(on, list, as_splunk_has(items[i])), parts@[1])
                    } else {
                        nothing()
                    },
            )
        },
        _ => Seq::empty(),
    }
}

/// What the parts of a call, or the values of `IN`, give, one after the other.
pub(in crate::spl) open spec fn parts_made(on: On, of: plain::Expr) -> Seq<Made>
    decreases of, 0nat,
{
    match of.says {
        plain::Says::Call(_, parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    made(on, parts@[i])
                } else {
                    nothing()
                },
        ),
        plain::Says::Among(_, items) => Seq::new(
            items@.len(),
            |i: int|
                if 0 <= i < items@.len() {
                    made(on, items@[i])
                } else {
                    nothing()
                },
        ),
        _ => Seq::empty(),
    }
}

/// What an expression gives. A time is a time where a field holds one, and where
/// [`known`] says the column is of times: `_time` plus or minus a number that is written
/// or computed, `now()` and `relative_time` (those two are [`calls`](super::calls)').
pub(in crate::spl) open spec fn value(on: On, of: plain::Expr) -> Value {
    made(on, of).v
}

/// Whether an expression holds as a condition: `where`, `if` and `case` take an
/// undecided one as false.
pub(in crate::spl) open spec fn truth(on: On, of: plain::Expr) -> bool {
    holds(made(on, of))
}

} // verus!
