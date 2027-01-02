//! What an expression of a filter means, apart from its lowering: the answers of
//! the profile (`data/catalogs/s1ql/mir/operators.toml` and `functions.toml`) as
//! definitions.
//!
//! An event meets a filter or it does not. What stands in quotation marks is the
//! profile's or its sources'. Where SentinelOne's pages do not say what a form does,
//! the profile lists what it may be: `other` is the second of two.
//!
//! It is of a query that SentinelOne's own checks accept (`opentide_s1ql::check`). Of
//! one that they refuse it says what the lowering makes, which nobody runs.
//! Nor is it of a filter with a regular expression that a module does not read
//! (`Lowered::unread`): here such a one matches nothing, and the module has a box.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_s1ql::reading::{
    Against, Form, Function, Literal, Math, Over, Part, Says, Sign, What,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Reply, Run, RunId, Site};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, chosen, length, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{time_or_missing, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, leaves, listed, one, own};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Case, Depends, Dialect, Fraction, Kind as Type, NoMatch, OnFail, OnFailure, Quotient, Repeats,
    Span, TextSide, TextUnit as Unit, Whole,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::kind::{Kind, Side};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, one_meets, plain as usual_test, says_so, there};

verus! {

// ---- What is asked
/// What a filter is asked of.
pub ghost struct Asked {
    /// What SentinelOne does where its pages do not say, and what its functions
    /// answer that a module does not compute.
    pub env: Env,
    /// The tokenizers of the module, which no operator reads.
    pub own: Map<Text, Text>,
    /// The language that the names of what is open begin with.
    pub language: Text,
    /// The text of the query.
    pub query: Text,
    /// The columns of the event.
    pub row: Record,
    /// The run whose time range `querystart()` and `queryend()` are the edges of.
    pub run: Run,
    /// What the function of one element that is asked calls its elements.
    pub elements: Map<Text, Value>,
    /// What the subqueries of a hunt found: the values of the column of each.
    pub found: Seq<Value>,
}

/// The same with an element at hand.
pub open spec fn with(q: Asked, name: Text, v: Value) -> Asked {
    Asked { elements: q.elements.insert(name, v), ..q }
}

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// The name of what the profile leaves open.
pub open spec fn open_name(q: Asked, name: Text) -> Text {
    q.language + ":"@ + name
}

/// Whether it is the second of two.
pub open spec fn other(q: Asked, name: Text) -> bool {
    (q.env.opened)(open_name(q, name)).nth == 1
}

/// "A box": a form that no page gives a meaning, or that SentinelOne refuses. What it
/// gives is for SentinelOne to say, from the event and the form.
pub open spec fn unsaid(q: Asked, name: Text, at: ByteSpan) -> Value {
    answer(q.env, name, seq![Value::Map(visible(q.row)), Value::Str(source_at(q.query, at))])
}

/// The same of a condition.
pub open spec fn unsaid_so(q: Asked, name: Text, at: ByteSpan) -> bool {
    one(unsaid(q, name, at)) == Value::Bool(true)
}

/// The name of the box of a form that a module does not say.
pub open spec fn form_name(of: Form) -> Text {
    match of {
        Form::Deep => "nesting"@,
        Form::Each => "any"@,
        Form::Lambda => "func"@,
        Form::Subquery => "subquery"@,
        Form::Where => "where"@,
        Form::Method => "method"@,
        Form::Broken => "expression"@,
    }
}

/// What the geolocation database has for an address. It is the same for every event
/// of a run (`steady`).
pub open spec fn located(e: Env, name: Text, args: Seq<Value>) -> Value {
    let call = means::Opaque {
        name,
        args: Seq::empty(),
        reads: Depends::Outside,
        repeats: Repeats::Always,
        on_failure: Some(OnFailure::Missing),
        holds: None,
    };
    let site = Site { run: RunId::Nth(0), way: Seq::empty() };
    match (e.boxes)(Ask { call, args, inputs: Seq::empty(), site }) {
        Reply::Gives(v) => v,
        Reply::Fails(_) => Value::Missing,
    }
}

/// Whether what is read outside of a query answers one question in one way. A box that
/// vouches for its answer asks another question than one that does not.
pub open spec fn steady(e: Env) -> bool {
    forall|a: Ask, b: Ask|
        #![trigger (e.boxes)(a), (e.boxes)(b)]
        a.call.name == b.call.name && a.call.reads is Outside && b.call.reads is Outside && a.args
            == b.args && a.inputs == b.inputs && a.call.holds == b.call.holds ==> (e.boxes)(a) == (
        e.boxes)(b)
}

/// What a function of the definition gives for these: one with no part of its own.
pub open spec fn core(e: Env, f: means::Function, args: Seq<Value>) -> Value {
    match call(e, f, args, false, |i: int, v: Value| Fate::Ok(Value::Missing)) {
        Ok(v) => v,
        Err(_) => Value::Missing,
    }
}

// ---- Fields and what they hold
/// What a published field holds: "the fields SentinelOne publishes have types".
/// "timestamp is the event's time." `None` for another field, and for one of another
/// type.
pub uninterp spec fn catalogued(name: Text) -> Option<Kind>;

/// The column a field is.
pub open spec fn column_of(name: Text) -> Text {
    if name == "timestamp"@ {
        "$time"@
    } else {
        name
    }
}

/// What an event has there; "a field an event does not have is null".
pub open spec fn read(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), column_of(name)))
}

/// What a hunt says of a column.
pub open spec fn held(what: Option<What>) -> Option<Kind> {
    match what {
        Some(What::Number) => Some(Kind::Number),
        Some(What::Text) => Some(Kind::Text),
        Some(What::Bool) => Some(Kind::Bool),
        Some(What::Time) => Some(Kind::Time),
        None => None,
    }
}

/// What a column that a command made has.
pub open spec fn read_column(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), name))
}

/// What the function of one element has at hand under a name.
pub open spec fn element(q: Asked, name: Text) -> Value {
    if q.elements.contains_key(name) {
        q.elements[name]
    } else {
        Value::Missing
    }
}

/// "* searches every field": every value of the event, those inside others too.
pub open spec fn everything(q: Asked) -> Value {
    Value::List(leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)))))
}

/// "A time is the number of nanoseconds since the epoch wherever it is computed
/// with."
pub open spec fn counted(e: Env, v: Value) -> Value {
    core(
        e,
        means::Function::Cast {
            to: Type::Int,
            on_fail: means::Choice::Set(OnFail::Missing),
            unit: Some(1),
            fraction: means::Choice::Set(Fraction::Cut),
        },
        seq![v],
    )
}

/// A value where it is computed with.
pub open spec fn computed(e: Env, kind: Option<Kind>, v: Value) -> Value {
    if kind == Some(Kind::Time) {
        counted(e, v)
    } else {
        v
    }
}

/// The kind of what is computed with.
pub open spec fn plain(kind: Option<Kind>) -> Option<Kind> {
    if kind == Some(Kind::Time) {
        Some(Kind::Number)
    } else {
        kind
    }
}

/// What one of two values is known to be.
pub open spec fn either(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    if plain(a) == plain(b) {
        plain(a)
    } else {
        None
    }
}

/// What a sum is known to be: "+ with a text joins".
pub open spec fn summed(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    if a == Some(Kind::Text) || b == Some(Kind::Text) {
        Some(Kind::Text)
    } else if plain(a) == Some(Kind::Number) && plain(b) == Some(Kind::Number) {
        Some(Kind::Number)
    } else {
        None
    }
}

/// How long the buckets are that a unit names, in nanoseconds: `1h`, `5 minutes`.
pub uninterp spec fn width_of(unit: Text) -> Option<int>;

/// The width of a `timebucket` of a time: "a number of buckets, auto or another value
/// is a box".
pub open spec fn bucketed(args: Seq<Part>, first: Option<Kind>) -> Option<int> {
    if args.len() == 1 {
        match args[0].says {
            Says::Literal(Literal::Text(unit)) => width_of(unit@),
            _ => None,
        }
    } else if args.len() == 2 && first == Some(Kind::Time) {
        match args[1].says {
            Says::Literal(Literal::Text(unit)) => width_of(unit@),
            _ => None,
        }
    } else {
        None
    }
}

/// What a call is known to give, from what its first two arguments are.
pub open spec fn kind_of_call(
    f: Function,
    args: Seq<Part>,
    first: Option<Kind>,
    second: Option<Kind>,
) -> Option<Kind> {
    match f {
        Function::Abs
        | Function::Ceiling
        | Function::Floor
        | Function::Sqrt
        | Function::Exp
        | Function::Ln
        | Function::Log
        | Function::Pow
        | Function::Len
        | Function::Number
        | Function::Start
        | Function::End
        | Function::Span
        | Function::Percent
        | Function::Size
        | Function::ListSum
        | Function::ListMean
        | Function::ListMin
        | Function::ListMax => Some(Kind::Number),
        Function::Lower
        | Function::Upper
        | Function::Trim
        | Function::TrimStart
        | Function::TrimEnd
        | Function::Substr
        | Function::Replace
        | Function::Join
        | Function::ToJson
        | Function::Text => Some(Kind::Text),
        Function::Bool
        | Function::IsEmpty
        | Function::IsBlank
        | Function::IsText
        | Function::IsIp
        | Function::IsIpv4
        | Function::IsIpv6
        | Function::InSubnet
        | Function::IsRfc1918
        | Function::Has
        | Function::IsRfc4193 => Some(Kind::Bool),
        Function::Min | Function::Max => if args.len() == 2 {
            either(first, second)
        } else {
            None
        },
        Function::Bucket => if bucketed(args, first) is Some {
            Some(Kind::Time)
        } else {
            None
        },
        _ => None,
    }
}

/// What an expression is known to give, where it gives something.
pub open spec fn kind_of(of: Part) -> Option<Kind>
    decreases of,
{
    match of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => Some(Kind::Bool),
        Says::Any(parts) => if forall|i: int|
            0 <= i < parts.len() ==> kind_of(#[trigger] parts[i]) == Some(Kind::Bool) {
            Some(Kind::Bool)
        } else {
            None
        },
        Says::Minus(_) => Some(Kind::Number),
        Says::Math(a, Math::Plus, b) => summed(kind_of(*a), kind_of(*b)),
        Says::Math(..) => Some(Kind::Number),
        Says::Choose(_, a, b) => either(kind_of(*a), kind_of(*b)),
        Says::Call(f, _, args) => kind_of_call(
            f,
            args@,
            if args.len() > 0 {
                kind_of(args[0])
            } else {
                None
            },
            if args.len() > 1 {
                kind_of(args[1])
            } else {
                None
            },
        ),
        Says::Field(name) => catalogued(name@),
        Says::Column(_, is) => held(is.what),
        Says::Either(_, a, b) => either(kind_of(*a), kind_of(*b)),
        Says::Over(Over::Any | Over::All, ..) => Some(Kind::Bool),
        Says::Literal(Literal::Text(_)) => Some(Kind::Text),
        Says::Literal(Literal::Number(_)) => Some(Kind::Number),
        Says::Literal(Literal::Bool(_)) => Some(Kind::Bool),
        _ => None,
    }
}

/// Whether an expression may give the text `NaN` for what is no number.
pub open spec fn maybe_nan(of: Part) -> bool
    decreases of,
{
    match of.says {
        Says::Minus(_) => true,
        Says::Math(..) => kind_of(of) != Some(Kind::Text),
        Says::Any(parts) => exists|i: int| 0 <= i < parts.len() && maybe_nan(#[trigger] parts[i]),
        Says::Choose(_, a, b) | Says::Either(_, a, b) => maybe_nan(*a) || maybe_nan(*b),
        // A command may have computed what a column has.
        Says::Column(_, is) => is.what is None || is.what == Some(What::Number),
        Says::Call(
            Function::Number
            | Function::ListSum
            | Function::ListMean
            | Function::ListMin
            | Function::ListMax,
            _,
            _,
        ) => true,
        Says::Call(Function::Min | Function::Max, _, args) => exists|i: int|
            0 <= i < args.len() && maybe_nan(#[trigger] args[i]),
        _ => false,
    }
}

// ---- Truth
/// "The first value where the condition is true: null, 0, false, NaN and an empty text
/// are not." A list of several values is none of these.
pub open spec fn truthy(nan: bool, v: Value) -> bool {
    &&& there(one(v))
    &&& key(v) != key(Value::Str(Seq::empty()))
    &&& key(v) != key(Value::Int(0))
    &&& key(v) != key(Value::Bool(false))
    &&& !(nan && key(v) == key(Value::Str("NaN"@)))
}

/// The same for `bool`: "false of null, 0, false and, open, an empty text; true of every
/// other value", of `NaN` too.
pub open spec fn truthy_bool(q: Asked, v: Value) -> bool {
    truthy(false, v) || (other(q, "empty-text-truth"@) && key(v) == key(Value::Str(Seq::empty())))
}

// ---- Literals and arithmetic
/// The number that digits write. `None` for one that no double holds.
pub open spec fn written_number(digits: Text) -> Option<Value> {
    match read_number(digits) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        v => v,
    }
}

/// What a literal stands for.
pub open spec fn written(of: Literal) -> Option<Value> {
    match of {
        Literal::Text(text) => Some(Value::Str(text@)),
        Literal::Number(digits) => written_number(digits@),
        Literal::Bool(is) => Some(Value::Bool(is)),
        Literal::Null => Some(Value::Missing),
    }
}

/// The text of a string.
pub open spec fn text_in(of: Literal) -> Text {
    match of {
        Literal::Text(text) => text@,
        _ => Seq::empty(),
    }
}

/// "The text NaN where one is none."
pub open spec fn or_nan(v: Value) -> Value {
    if v is Missing {
        Value::Str("NaN"@)
    } else {
        v
    }
}

/// An operand of arithmetic: what is not known to be a number is one where it is an
/// `int` or a `real`, so that a text of digits is none, nor an array that a function
/// made, also one of a single number. An array that a column holds is one here only if
/// it has several values: a column of one value reads as that value.
pub open spec fn operand(kind: Option<Kind>, v: Value) -> Value {
    if plain(kind) == Some(Kind::Number) || v is Int || v is Real {
        v
    } else {
        Value::Missing
    }
}

/// Whether a value is the number 0.
pub open spec fn is_zero(v: Value) -> bool {
    number(v) matches Some(n) && key(n) == key(Value::Int(0))
}

/// What an operand of arithmetic is known to be.
pub open spec fn side(of: Part) -> Side {
    Side { kind: plain(kind_of(of)), nan: maybe_nan(of) }
}

/// Whether an operand of `+` is a text. `NaN` and `Infinity` are none where they stand
/// for what arithmetic gives.
pub open spec fn is_text(of: Side, v: Value) -> bool {
    of.kind == Some(Kind::Text) || (of.kind is None && v is Str && !(of.nan && (v == Value::Str(
        "NaN"@,
    ) || v == Value::Str("Infinity"@))))
}

/// "The two texts put together", a number as it is printed. What a null prints is
/// open: nothing, or the word.
pub open spec fn joined(q: Asked, a: Value, b: Value) -> Value {
    let missing = if other(q, "null-in-text"@) {
        "null"@
    } else {
        ""@
    };
    core(q.env, means::Function::Concat { missing: means::Choice::Set(missing) }, seq![a, b])
}

/// "Arithmetic of two numbers, the text NaN where one is none; + with a text joins;
/// dividing by zero gives the text Infinity." The sign of a remainder is open.
pub open spec fn math(q: Asked, ka: Side, a: Value, op: Math, kb: Side, b: Value) -> Value {
    let of = seq![operand(ka.kind, a), operand(kb.kind, b)];
    match op {
        Math::Plus => if is_text(ka, a) || is_text(kb, b) {
            joined(q, a, b)
        } else {
            or_nan(core(q.env, means::Function::Add, of))
        },
        Math::Minus => or_nan(core(q.env, means::Function::Subtract, of)),
        Math::Times => or_nan(core(q.env, means::Function::Multiply, of)),
        Math::Rest => {
            let result = if other(q, "remainder-sign"@) {
                Whole::Floor
            } else {
                Whole::Truncate
            };
            or_nan(core(q.env, means::Function::Modulo { result: means::Choice::Set(result) }, of))
        },
        Math::Over => if number(of[0]) is Some && is_zero(of[1]) {
            Value::Str("Infinity"@)
        } else {
            or_nan(
                core(
                    q.env,
                    means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
                    of,
                ),
            )
        },
    }
}

/// `-x`.
pub open spec fn negative(q: Asked, kind: Option<Kind>, v: Value) -> Value {
    or_nan(core(q.env, means::Function::Subtract, seq![Value::Int(0), operand(kind, v)]))
}

/// What a value has under some keys, one after another.
pub open spec fn under(e: Env, v: Value, keys: Seq<Text>) -> Value
    decreases keys.len(),
{
    if keys.len() == 0 {
        v
    } else {
        core(e, means::Function::Get, seq![under(e, v, keys.drop_last()), Value::Str(keys.last())])
    }
}

// ---- Functions of one row
/// "The documentation says the operator ignores letter case and does not say which
/// case folding."
pub open spec fn case_of(q: Asked, exact: bool) -> Case {
    if exact {
        Case::Exact
    } else if other(q, "fold"@) {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// By which case mapping `lower` and `upper` change a letter.
pub open spec fn mapping(q: Asked) -> Case {
    if other(q, "case-mapping"@) {
        Case::Full
    } else {
        Case::Simple
    }
}

/// "The documentation says characters, and does not say whether one outside the basic
/// plane counts once or twice."
pub open spec fn unit(q: Asked) -> Unit {
    if other(q, "length-unit"@) {
        Unit::Char
    } else {
        Unit::Utf16
    }
}

/// The whole number that an argument is as written.
pub open spec fn written_int(of: Part) -> Option<int> {
    match of.says {
        Says::Literal(Literal::Number(digits)) => match written_number(digits@) {
            Some(Value::Int(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The text that an argument is as written.
pub open spec fn written_text(of: Part) -> Option<Text> {
    match of.says {
        Says::Literal(Literal::Text(text)) => Some(text@),
        _ => None,
    }
}

/// A replacement as the definition writes it: `$1` is a group in both, and `\$` is a
/// dollar sign. `None` for another `$` or backslash, which no page explains, and for
/// `$10`, which may be the tenth group or the first and a 0.
pub open spec fn replacement(of: Text) -> Option<Text>
    decreases of.len(),
{
    let digit = |c: char| '0' <= c <= '9';
    if of.len() == 0 {
        Some(Seq::empty())
    } else if of[0] == '\\' {
        if of.len() > 1 && of[1] == '$' {
            match replacement(of.skip(2)) {
                Some(rest) => Some(seq!['$', '$'] + rest),
                None => None,
            }
        } else {
            None
        }
    } else if of[0] == '$' {
        if of.len() > 1 && digit(of[1]) && !(of.len() > 2 && digit(of[2])) {
            match replacement(of.skip(2)) {
                Some(rest) => Some(seq!['$', of[1]] + rest),
                None => None,
            }
        } else {
            None
        }
    } else {
        match replacement(of.skip(1)) {
            Some(rest) => Some(seq![of[0]] + rest),
            None => None,
        }
    }
}

/// "Only whitespace, ASCII or Unicode": the pattern of each.
pub open spec fn blank(q: Asked) -> Text {
    if other(q, "blank"@) {
        "^[\\t-\\r \\u001c-\\u001f\\u0085\\u00a0\\u1680\\u2000-\\u200a\\u2028\\u2029\\u202f\\u205f\\u3000]*$"@
    } else {
        "^[ \\t\\n\\r\\f]*$"@
    }
}

/// Whether one of a value's elements meets one of these.
pub open spec fn meets_one(q: Asked, op: means::Op, case: Case, v: Value, of: Seq<Value>) -> bool {
    one_meets(q.env, q.own, op, case, v, of)
}

/// Whether a value passes a test that is true of what is not there (`"missing": true`):
/// it fails only where each element of the value is told not to meet it.
pub open spec fn passes(q: Asked, op: means::Op, case: Case, v: Value, of: Value) -> bool {
    listed(one(v)).len() == 0 || exists|i: int|
        0 <= i < listed(one(v)).len() && !(compare(
            q.env,
            q.own,
            usual_test(op, case),
            #[trigger] listed(one(v))[i],
            of,
        ) is False)
}

/// Whether an address is in one of these networks.
pub open spec fn in_one(q: Asked, v: Value, networks: Seq<Text>) -> bool {
    meets_one(q, means::Op::Cidr, Case::Exact, v, networks.map_values(|n: Text| Value::Str(n)))
}

/// Of a function that is a test, whether it holds. `None` for another function, and for
/// one that has not its arguments.
pub open spec fn tested(q: Asked, f: Function, args: Seq<Part>, vs: Seq<Value>) -> Option<bool> {
    let v = vs[0];
    if args.len() != (if f is InSubnet || f is Has {
        2nat
    } else {
        1
    }) {
        None
    } else {
        match f {
            Function::Bool => Some(truthy_bool(q, v)),
            Function::IsEmpty => Some(
                passes(q, means::Op::Eq, Case::Exact, v, Value::Str(Seq::empty())),
            ),
            Function::IsBlank => Some(
                passes(
                    q,
                    means::Op::Regex(
                        means::Choice::Set(Dialect::Java),
                        Seq::empty(),
                        means::Choice::Set(Span::Whole),
                    ),
                    Case::Exact,
                    v,
                    Value::Str(blank(q)),
                ),
            ),
            // `NaN` is a text too.
            Function::IsText => Some(v is Str),
            Function::IsIp => Some(in_one(q, v, seq!["0.0.0.0/0"@, "::/0"@])),
            Function::IsIpv4 => Some(in_one(q, v, seq!["0.0.0.0/0"@])),
            Function::IsIpv6 => Some(in_one(q, v, seq!["::/0"@])),
            Function::InSubnet => Some(
                meets_one(q, means::Op::Cidr, Case::Exact, v, listed(one(vs[1]))),
            ),
            Function::IsRfc1918 => Some(
                in_one(
                    q,
                    v,
                    seq!["10.0.0.0/8"@, "172.16.0.0/12"@, "192.168.0.0/16"@, "127.0.0.0/8"@],
                ),
            ),
            Function::IsRfc4193 => Some(in_one(q, v, seq!["fc00::/7"@])),
            // "Whether an element is equal, letter case as written."
            Function::Has => Some(meets_one(q, means::Op::Eq, Case::Exact, v, listed(one(vs[1])))),
            _ => None,
        }
    }
}

/// `trim` of white space, "or of the characters of a constant second argument".
pub open spec fn trimmed(q: Asked, side: TextSide, args: Seq<Part>, vs: Seq<Value>) -> Option<
    Value,
> {
    let of = |chars: Option<Text>|
        core(q.env, means::Function::Trim { chars, side: means::Choice::Set(side) }, seq![vs[0]]);
    if args.len() == 1 {
        Some(of(None))
    } else if args.len() == 2 {
        match written_text(args[1]) {
            // A module names no empty set of characters: a box.
            Some(chars) if chars.len() > 0 => Some(of(Some(chars))),
            _ => None,
        }
    } else {
        None
    }
}

/// `min(a, b)` and `max(a, b)`. "No page says what min and max of two values give when
/// one is null": the other, or null.
pub open spec fn extreme(q: Asked, f: means::Function, vs: Seq<Value>) -> Value {
    if other(q, "least-missing"@) && !(there(vs[0]) && there(vs[1])) {
        Value::Missing
    } else {
        core(q.env, f, vs)
    }
}

/// `string(x)`. "Missing values will be rendered as null": the value or, open, the word.
pub open spec fn printed(q: Asked, v: Value) -> Value {
    if v is Missing && other(q, "text-of-null"@) {
        Value::Str("null"@)
    } else {
        v
    }
}

/// A part of a hundred: "100 * x / the sum".
pub open spec fn percent(e: Env, vs: Seq<Value>) -> Value {
    core(
        e,
        means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
        seq![core(e, means::Function::Multiply, seq![Value::Int(100), vs[0]]), vs[1]],
    )
}

/// An edge of the query's time range, or how long it is, in units of so many
/// nanoseconds: "in the unit given, else in nanoseconds".
pub open spec fn edge(q: Asked, f: Function, args: Seq<Part>) -> Option<Value> {
    let (start, end) = (time_or_missing(q.run.start), time_or_missing(q.run.end));
    let unit = if args.len() == 0 {
        Some(1int)
    } else if args.len() == 1 {
        match written_text(args[0]) {
            Some(unit) => width_of(unit),
            None => None,
        }
    } else {
        None
    };
    match unit {
        Some(unit) => Some(
            core(
                q.env,
                means::Function::Cast {
                    to: Type::Int,
                    on_fail: means::Choice::Set(OnFail::Missing),
                    unit: Some(unit),
                    fraction: means::Choice::Set(Fraction::Cut),
                },
                seq![
                    match f {
                        Function::Start => start,
                        Function::End => end,
                        _ => core(q.env, means::Function::Subtract, seq![end, start]),
                    },
                ],
            ),
        ),
        None => None,
    }
}

/// Whether an element of a list is a number.
pub open spec fn is_number(v: Value) -> bool {
    v is Int || v is Real
}

/// Whether every element of a list is a number, or, where that is allowed, null.
pub open spec fn all_numbers(or_null: bool, of: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_number(#[trigger] of[i]) || or_null && !there(of[i])
}

/// The numbers of a list.
pub open spec fn numbers_in(v: Value) -> Value {
    Value::List(
        chosen(listed(v), Seq::new(listed(v).len(), |i: int| Value::Bool(is_number(listed(v)[i])))),
    )
}

/// "Over the numbers of the list, NaN where one is no number"; the sum of nulls and of
/// none is 0, and nothing is said of what is no list.
pub open spec fn over_numbers(e: Env, f: Function, v: Value) -> Value {
    if f is ListSum && v == Value::List(Seq::empty()) {
        Value::Int(0)
    } else if !there(v) {
        Value::Missing
    } else if !all_numbers(f is ListSum, listed(v)) {
        Value::Str("NaN"@)
    } else if f is ListSum {
        let sum = core(e, means::Function::ListSum, seq![numbers_in(v)]);
        if sum is Missing {
            Value::Int(0)
        } else {
            sum
        }
    } else if f is ListMean {
        or_nan(
            core(
                e,
                means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
                seq![
                    core(e, means::Function::ListSum, seq![v]),
                    core(e, means::Function::Size, seq![v]),
                ],
            ),
        )
    } else {
        let end = if f is ListMin {
            0
        } else {
            -1
        };
        or_nan(
            core(
                e,
                means::Function::Get,
                seq![core(e, means::Function::ListSort, seq![v]), Value::Int(end)],
            ),
        )
    }
}

/// The place that an index says: a computed one is a whole number, its fraction cut.
pub open spec fn index(e: Env, of: Part, v: Value) -> Value {
    if written_int(of) is Some {
        v
    } else {
        core(
            e,
            means::Function::Cast {
                to: Type::Int,
                on_fail: means::Choice::Set(OnFail::Missing),
                unit: None,
                fraction: means::Choice::Set(Fraction::Cut),
            },
            seq![v],
        )
    }
}

/// `slice(from)` and `slice(from, to)`: the elements from the first to the second, which
/// is not one of them. A module says it where both are counted from the start, or where
/// only the first is given.
pub open spec fn sliced(e: Env, args: Seq<Part>, v: Value) -> Option<Value> {
    let of = |count: Seq<Value>, from: int|
        core(e, means::Function::Slice, seq![v, Value::Int(from)] + count);
    if args.len() == 2 {
        match written_int(args[1]) {
            Some(from) => Some(of(Seq::empty(), from)),
            None => None,
        }
    } else if args.len() == 3 {
        match (written_int(args[1]), written_int(args[2])) {
            (Some(from), Some(to)) if from >= 0 && to >= 0 => Some(
                of(
                    seq![
                        Value::Int(
                            if to < from {
                                0
                            } else {
                                to - from
                            },
                        ),
                    ],
                    from,
                ),
            ),
            _ => None,
        }
    } else {
        None
    }
}

/// How many groups a pattern has, as Java reads it: its parentheses that a backslash
/// does not escape and that are in no class, but for those that begin with `(?` and are
/// no named group.
pub open spec fn groups(pattern: Text) -> nat {
    groups_from(pattern, Within { classes: 0, first: false, quoted: false })
}

/// Where in a pattern a character stands.
pub struct Within {
    /// How many classes it is in: Java has one inside another.
    pub classes: nat,
    /// Whether it is the first of its class, where a `]` is a character of it.
    pub first: bool,
    /// Whether it is between `\Q` and `\E`, where each character is itself.
    pub quoted: bool,
}

/// How many groups the rest of a pattern has.
pub open spec fn groups_from(rest: Text, at: Within) -> nat
    decreases rest.len(),
{
    let next = |i: int|
        if i < rest.len() {
            rest[i]
        } else {
            ' '
        };
    let one = Within { first: false, ..at };
    if rest.len() == 0 {
        0
    } else if at.quoted {
        if rest[0] == '\\' && next(1) == 'E' {
            groups_from(rest.skip(2), Within { quoted: false, ..at })
        } else {
            groups_from(rest.skip(1), one)
        }
    } else if rest[0] == '\\' {
        if rest.len() == 1 {
            0
        } else if next(1) == 'Q' {
            groups_from(rest.skip(2), Within { quoted: true, ..at })
        } else {
            groups_from(rest.skip(2), one)
        }
    } else if rest[0] == '[' {
        let inside = Within { classes: at.classes + 1, first: true, quoted: false };
        if next(1) == '^' {
            groups_from(rest.skip(2), inside)
        } else {
            groups_from(rest.skip(1), inside)
        }
    } else if at.classes > 0 {
        if rest[0] == ']' && !at.first {
            groups_from(rest.skip(1), Within { classes: (at.classes - 1) as nat, ..one })
        } else {
            groups_from(rest.skip(1), one)
        }
    } else if rest[0] == '(' && (next(1) != '?' || next(2) == '<' && next(3) != '=' && next(3)
        != '!' && rest.len() > 3) {
        1 + groups_from(rest.skip(1), one)
    } else {
        groups_from(rest.skip(1), one)
    }
}

/// "Every match of a constant pattern, its first group where it has one, null where
/// none": or, open, an empty array.
pub open spec fn all_matches(q: Asked, exact: bool, args: Seq<Part>, v: Value) -> Option<Value> {
    let most = if args.len() == 3 {
        written_int(args[2])
    } else {
        None
    };
    if (args.len() == 2 || args.len() == 3 && most is Some && 0 < most->0 <= u32::MAX)
        && written_text(args[1]) is Some {
        let pattern = written_text(args[1])->0;
        Some(
            core(
                q.env,
                means::Function::Capture {
                    pattern,
                    flags: Seq::empty(),
                    dialect: means::Choice::Set(Dialect::Java),
                    case: means::Choice::Set(case_of(q, exact)),
                    group: Some(
                        means::CaptureGroup::Number(
                            if groups(pattern) > 0 {
                                1
                            } else {
                                0
                            },
                        ),
                    ),
                    no_match: means::Choice::Set(
                        if other(q, "no-match"@) {
                            NoMatch::Empty
                        } else {
                            NoMatch::Missing
                        },
                    ),
                    all: means::Choice::Set(true),
                    max: match most {
                        Some(n) => Some(means::Choice::Set(n as nat)),
                        None => None,
                    },
                },
                seq![v],
            ),
        )
    } else {
        None
    }
}

/// Whether a text splits as it is written: with no sign of a regular expression.
pub open spec fn plain_between(of: Text) -> bool {
    let signs = "\\.*+?()[]{}|^$"@;
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> !signs.contains(#[trigger] of[i])
}

/// Whether a text has a letter, of any alphabet.
pub uninterp spec fn has_letters(of: Text) -> bool;

/// "split at a delimiter with no character of a regular expression; else a box": one
/// whose letters may be of either case is a box too.
pub open spec fn parted(q: Asked, exact: bool, args: Seq<Part>, v: Value) -> Option<Value> {
    if args.len() != 2 && args.len() != 3 {
        None
    } else {
        match written_text(args[1]) {
            Some(between) if plain_between(between) && (exact || !has_letters(between)) => {
                let all = core(q.env, means::Function::Split, seq![v, Value::Str(between)]);
                if args.len() == 2 {
                    Some(all)
                } else {
                    match written_int(args[2]) {
                        Some(most) if most >= 0 => Some(
                            core(
                                q.env,
                                means::Function::Slice,
                                seq![all, Value::Int(0), Value::Int(most)],
                            ),
                        ),
                        _ => None,
                    }
                }
            },
            _ => None,
        }
    }
}

/// The elements of a list that are in another too, letter case as written.
pub open spec fn in_both(q: Asked, a: Value, b: Value) -> Value {
    if a is Missing {
        Value::Missing
    } else {
        Value::List(
            chosen(
                listed(a),
                listed(a).map_values(
                    |x: Value|
                        Value::Bool(meets_one(q, means::Op::Eq, Case::Exact, x, listed(one(b)))),
                ),
            ),
        )
    }
}

/// What a function of an array gives, or one that makes an array.
pub open spec fn of_array(q: Asked, f: Function, args: Seq<Part>, vs: Seq<Value>) -> Option<Value> {
    let e = q.env;
    let of = |f: means::Function, n: nat|
        if args.len() == n {
            Some(core(e, f, vs))
        } else {
            None
        };
    match f {
        Function::Start | Function::End | Function::Span => edge(q, f, args),
        Function::Percent => if args.len() == 2 {
            Some(percent(e, vs))
        } else {
            None
        },
        // "The list of its literal values, none of them null; else a box."
        Function::List => if forall|i: int|
            0 <= i < args.len() ==> ((#[trigger] args[i]).says matches Says::Literal(of) && written(
                of,
            ) is Some && !(of is Null)) {
            Some(core(e, means::Function::List, vs))
        } else {
            None
        },
        Function::Size => of(means::Function::Size, 1),
        Function::Distinct => of(means::Function::ListDistinct, 1),
        Function::Sorted => of(means::Function::ListSort, 1),
        Function::ListSum
        | Function::ListMean
        | Function::ListMin
        | Function::ListMax => if args.len() == 1 {
            Some(over_numbers(e, f, vs[0]))
        } else {
            None
        },
        Function::Get => if args.len() == 2 {
            Some(core(e, means::Function::Get, seq![vs[0], index(e, args[1], vs[1])]))
        } else {
            None
        },
        Function::Concat => of(means::Function::ListConcat, 2),
        // "The elements in both."
        Function::Intersect => if args.len() == 2 {
            Some(in_both(q, vs[0], vs[1]))
        } else {
            None
        },
        // "The elements joined, with , where no separator is given."
        Function::Join => if args.len() == 1 {
            Some(core(e, means::Function::Join, seq![vs[0], Value::Str(","@)]))
        } else if args.len() == 2 && written_text(args[1]) is Some {
            Some(core(e, means::Function::Join, vs))
        } else {
            None
        },
        Function::Slice => sliced(e, args, vs[0]),
        Function::Matches(exact) => all_matches(q, exact, args, vs[0]),
        Function::Split(exact) => parted(q, exact, args, vs[0]),
        Function::FromJson => of(
            means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) },
            1,
        ),
        // An array of one element, read from a column, is that element.
        Function::ToJson => if args.len() == 1 {
            Some(
                core(
                    e,
                    means::Function::ToJson,
                    seq![core(e, means::Function::Slice, seq![vs[0], Value::Int(0)])],
                ),
            )
        } else {
            None
        },
        _ => None,
    }
}

/// What a function of a value gives. `None` for one that a module does not compute,
/// or not with these arguments. `time` is what a `timebucket` reads.
pub open spec fn given(
    q: Asked,
    f: Function,
    args: Seq<Part>,
    vs: Seq<Value>,
    time: Value,
) -> Option<Value> {
    let e = q.env;
    let of_one = |f: means::Function|
        if args.len() == 1 {
            Some(core(e, f, vs))
        } else {
            None
        };
    let of_two = |f: means::Function|
        if args.len() == 2 {
            Some(core(e, f, vs))
        } else {
            None
        };
    let cast = |to: Type|
        means::Function::Cast {
            to,
            on_fail: means::Choice::Set(OnFail::Missing),
            unit: None,
            fraction: means::Choice::Set(Fraction::Cut),
        };
    match f {
        Function::Abs => of_one(means::Function::Abs),
        Function::Ceiling => of_one(means::Function::Ceil),
        Function::Floor => of_one(means::Function::Floor),
        Function::Sqrt => of_one(means::Function::Sqrt),
        Function::Exp => of_one(means::Function::Exp),
        Function::Ln => of_one(means::Function::Log { base: None }),
        Function::Pow => of_two(means::Function::Pow),
        // "log(x) is to base 10; log(x, y) to base y where y is a constant."
        Function::Log => if args.len() == 1 {
            of_one(means::Function::Log { base: Some(Value::Int(10)) })
        } else if args.len() == 2 {
            match written_int(args[1]) {
                Some(base) if base > 1 => Some(
                    core(e, means::Function::Log { base: Some(Value::Int(base)) }, seq![vs[0]]),
                ),
                _ => None,
            }
        } else {
            None
        },
        Function::Min => if args.len() == 2 {
            Some(extreme(q, means::Function::Least, vs))
        } else {
            None
        },
        Function::Max => if args.len() == 2 {
            Some(extreme(q, means::Function::Greatest, vs))
        } else {
            None
        },
        Function::Len => of_one(means::Function::Length { unit: means::Choice::Set(unit(q)) }),
        Function::Lower => of_one(means::Function::Lower { case: means::Choice::Set(mapping(q)) }),
        Function::Upper => of_one(means::Function::Upper { case: means::Choice::Set(mapping(q)) }),
        Function::Trim => trimmed(q, TextSide::Both, args, vs),
        Function::TrimStart => trimmed(q, TextSide::Start, args, vs),
        Function::TrimEnd => trimmed(q, TextSide::End, args, vs),
        // "substr(x, y) drops the first y characters; substr(x, y, z) is z characters
        // from y; a negative or computed bound is a box."
        Function::Substr => if (args.len() == 2 || args.len() == 3) && forall|i: int|
            1 <= i < args.len() ==> (written_int(#[trigger] args[i]) matches Some(n) && n >= 0) {
            Some(core(e, means::Function::Substring { unit: means::Choice::Set(unit(q)) }, vs))
        } else {
            None
        },
        // "A replace of an RE2 pattern, ignoring letter case."
        Function::Replace => if args.len() == 3 {
            match (written_text(args[1]), written_text(args[2])) {
                (Some(pattern), Some(text)) => match replacement(text) {
                    Some(text) if pattern.len() > 0 => Some(
                        core(
                            e,
                            means::Function::Replace {
                                dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
                                case: means::Choice::Set(case_of(q, false)),
                                first: means::Choice::Set(false),
                            },
                            seq![vs[0], Value::Str(pattern), Value::Str(text)],
                        ),
                    ),
                    _ => None,
                },
                _ => None,
            }
        } else {
            None
        },
        Function::Text => if args.len() == 1 {
            Some(printed(q, core(e, cast(Type::Str), vs)))
        } else {
            None
        },
        // "number of a text that is none" is NaN too, and of null 0.
        Function::Number => if args.len() == 1 {
            Some(
                if there(vs[0]) {
                    or_nan(core(e, cast(Type::Real), vs))
                } else {
                    Value::Int(0)
                },
            )
        } else {
            None
        },
        // "The start of the bucket of the width the last argument names, in UTC."
        Function::Bucket => match bucketed(
            args,
            if args.len() > 0 {
                kind_of(args[0])
            } else {
                None
            },
        ) {
            Some(width) => Some(
                core(
                    e,
                    means::Function::Bin {
                        width: means::Choice::Set(Value::Duration(width)),
                        origin: None,
                    },
                    seq![time],
                ),
            ),
            None => None,
        },
        _ => of_array(q, f, args, vs),
    }
}

/// What a call gives, from the values of its arguments: a function of SentinelOne's
/// that a module does not compute has SentinelOne's answer for them.
pub open spec fn called(
    q: Asked,
    f: Function,
    name: Text,
    args: Seq<Part>,
    vs: Seq<Value>,
    time: Value,
    at: ByteSpan,
) -> Value {
    match f {
        Function::Located => located(q.env, name, vs),
        Function::Computed | Function::Listed | Function::Unlisted => answer(q.env, name, vs),
        _ => match tested(q, f, args, vs) {
            Some(holds) => Value::Bool(holds),
            None => match given(q, f, args, vs, time) {
                Some(v) => v,
                None => unsaid(q, name, at),
            },
        },
    }
}

// ---- Comparisons
/// What a comparison is of.
pub ghost struct Subject {
    /// Its value, a time being one.
    pub v: Value,
    /// What it is known to be.
    pub kind: Option<Kind>,
    /// Whether it is a field of the event, which a quoted number is converted for.
    pub own: bool,
    /// Whether it may be `NaN`.
    pub nan: bool,
}

/// The subject that an expression is.
pub open spec fn subject(of: Part, v: Value) -> Subject {
    Subject {
        v,
        kind: kind_of(of),
        own: match of.says {
            Says::Field(_) => true,
            Says::Column(_, is) => is.own,
            _ => false,
        },
        nan: maybe_nan(of),
    }
}

/// Whether a value stands in an order, and is equal to itself: `NaN` is not. "64-bit IEEE
/// floating-point numbers."
pub open spec fn compares(nan: bool, v: Value) -> bool {
    nan ==> there(one(v)) && key(v) != key(Value::Str("NaN"@))
}

/// The time that a number of nanoseconds is.
pub open spec fn moment(e: Env, v: Value) -> Value {
    core(
        e,
        means::Function::Cast {
            to: Type::Time,
            on_fail: means::Choice::Set(OnFail::Missing),
            unit: Some(1),
            fraction: means::Choice::Set(Fraction::Cut),
        },
        seq![v],
    )
}

/// Whether an operator orders.
pub open spec fn orders(sign: Sign) -> bool {
    sign is Lt || sign is Le || sign is Gt || sign is Ge
}

/// Whether one matches text.
pub open spec fn matches_text(sign: Sign) -> bool {
    sign is Contains || sign is Matches || sign is Prefix || sign is Suffix
}

/// What a literal may be against a subject. "A quoted number against a numeric field is
/// that number"; against a field of no known type it is both. "A number orders no text,
/// and whether it equals a text of its digits is open" (`digits`). "in does not match"
/// null.
pub open spec fn stands_for(e: Env, s: Subject, sign: Sign, of: Literal, digits: bool) -> Seq<
    Value,
> {
    match of {
        Literal::Text(text) => match written_number(text@) {
            Some(n) if s.own && s.kind == Some(Kind::Time) => seq![moment(e, n)],
            Some(n) if s.own && s.kind == Some(Kind::Number) => seq![n],
            Some(n) if s.own && s.kind is None => seq![Value::Str(text@), n],
            _ => seq![Value::Str(text@)],
        },
        Literal::Number(text) => match written(of) {
            Some(n) => if s.kind == Some(Kind::Time) {
                seq![moment(e, n)]
            } else if digits && asks_digits(s, sign, of) {
                seq![n, Value::Str(text@)]
            } else {
                seq![n]
            },
            None => seq![],
        },
        Literal::Bool(is) => seq![Value::Bool(is)],
        Literal::Null => seq![],
    }
}

/// Whether no page says if a literal equals a text of its digits.
pub open spec fn asks_digits(s: Subject, sign: Sign, of: Literal) -> bool {
    of is Number && s.own && !orders(sign) && s.kind != Some(Kind::Number) && s.kind != Some(
        Kind::Time,
    )
}

/// The same of several literals.
pub open spec fn stand_for(e: Env, s: Subject, sign: Sign, of: Seq<Literal>, digits: bool) -> Seq<
    Value,
>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        stand_for(e, s, sign, of.drop_last(), digits) + stands_for(e, s, sign, of.last(), digits)
    }
}

/// The operator of the definition that an operator is.
pub open spec fn op_of(sign: Sign) -> means::Op {
    match sign {
        Sign::Lt => means::Op::Lt,
        Sign::Le => means::Op::Le,
        Sign::Gt => means::Op::Gt,
        Sign::Ge => means::Op::Ge,
        Sign::Contains(_) => means::Op::Contains,
        Sign::Prefix(_) => means::Op::Prefix,
        Sign::Suffix(_) => means::Op::Suffix,
        Sign::Matches(_) => means::Op::Regex(
            means::Choice::Set(Dialect::Java),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
        _ => means::Op::Eq,
    }
}

/// How it compares letter case: "=, ==, != and in compare letter case as written, and
/// so do the ordering operators".
pub open spec fn sign_case(q: Asked, sign: Sign) -> Case {
    match sign {
        Sign::In(exact)
        | Sign::Contains(exact)
        | Sign::Matches(exact)
        | Sign::Prefix(exact)
        | Sign::Suffix(exact) => case_of(q, exact),
        _ => Case::Exact,
    }
}

/// The name of an operator's box.
pub open spec fn sign_name(sign: Sign) -> Text {
    match sign {
        Sign::EqAnycase => "=:anycase"@,
        Sign::Not => "not"@,
        Sign::Modified => "modifier"@,
        Sign::Matches(_) => "matches"@,
        _ => "contains"@,
    }
}

/// The longest pattern that `matches` takes, in bytes.
pub open spec fn too_long(pattern: Text) -> bool {
    length(pattern, Unit::Byte) > 1000
}

/// "contains, any item; ignores letter case unless :matchcase; a number is not
/// matched", and so for the other operators on text.
pub open spec fn text_meets(
    q: Asked,
    s: Subject,
    sign: Sign,
    of: Seq<Literal>,
    at: ByteSpan,
) -> bool {
    if s.kind == Some(Kind::Time) || s.own && (s.kind == Some(Kind::Number) || s.kind == Some(
        Kind::Bool,
    )) {
        false
    } else if exists|i: int| 0 <= i < of.len() && !(#[trigger] of[i] is Text) {
        unsaid_so(q, "contains"@, at)
    } else if sign is Matches && exists|i: int|
        0 <= i < of.len() && too_long(text_in(#[trigger] of[i])) {
        unsaid_so(q, "matches"@, at)
    } else {
        meets_one(
            q,
            op_of(sign),
            sign_case(q, sign),
            s.v,
            Seq::new(of.len(), |i: int| Value::Str(text_in(of[i]))),
        )
    }
}

/// A comparison with literals: with one of them. "!= is eq negated, true on an absent
/// field".
pub open spec fn literal_meets(
    q: Asked,
    s: Subject,
    sign: Sign,
    of: Seq<Literal>,
    at: ByteSpan,
) -> bool {
    if exists|i: int| 0 <= i < of.len() && written(#[trigger] of[i]) is None {
        unsaid_so(q, "number"@, at)
    } else if matches_text(sign) {
        text_meets(q, s, sign, of, at)
    } else {
        let digits = other(q, "number-against-text"@);
        meets_one(q, op_of(sign), sign_case(q, sign), s.v, stand_for(q.env, s, sign, of, digits))
            != (sign is Ne)
    }
}

/// A comparison with an expression, whose value is `v`. "If both inputs are null, then
/// they are treated as equal", which `<=` and `>=` hold for too.
/// Two times are compared as they are, and one with anything else as the number it is.
pub open spec fn value_meets(
    q: Asked,
    s: Subject,
    sign: Sign,
    kind: Option<Kind>,
    v: Value,
    at: ByteSpan,
) -> bool {
    let both = s.kind == Some(Kind::Time) && kind == Some(Kind::Time);
    let (a, b) = if both {
        (s.v, v)
    } else {
        (computed(q.env, s.kind, s.v), computed(q.env, kind, v))
    };
    let meets = meets_one(q, op_of(sign), sign_case(q, sign), a, listed(one(b))) && compares(
        s.nan,
        a,
    );
    match sign {
        // The pattern of a field.
        Sign::Matches(_) => unsaid_so(q, "matches"@, at),
        Sign::Eq | Sign::Le | Sign::Ge => meets || !there(a) && !there(b),
        Sign::Ne => !(meets || !there(a) && !there(b)),
        _ => meets,
    }
}

/// A comparison of a subject. `v` is the value of an expression it is with. "field = *:
/// the field is there and not null"; "!= null: the same test as field = *".
pub open spec fn meets(
    q: Asked,
    s: Subject,
    sign: Sign,
    with: Against,
    v: Value,
    at: ByteSpan,
) -> bool {
    match with {
        Against::List(of) => literal_meets(
            q,
            s,
            sign,
            of@.map_values(|x: (Literal, ByteSpan)| x.0),
            at,
        ),
        Against::Part(of) => match of.says {
            Says::Star => match sign {
                Sign::Eq => there(s.v),
                Sign::Ne => unsaid_so(q, "!= *"@, at),
                _ => unsaid_so(q, "*"@, at),
            },
            Says::Literal(Literal::Null) => match sign {
                Sign::Ne => there(s.v),
                Sign::Eq => unsaid_so(q, "== null"@, at),
                _ => unsaid_so(q, "null"@, at),
            },
            Says::Literal(of) => literal_meets(q, s, sign, seq![of], at),
            Says::Other(Form::Subquery) => unsaid_so(q, "subquery"@, at),
            // "The field is one of the values of the column the query gives."
            Says::Found(_) => match sign {
                Sign::In(_) => value_meets(q, s, sign, None, v, at),
                _ => unsaid_so(q, "subquery"@, at),
            },
            _ => value_meets(q, s, sign, kind_of(*of), v, at),
        },
    }
}

/// Whether SentinelOne reads the operator, and what it finds where it does not: "a 1.0
/// operator is accepted and matches nothing"; "not in with one value returns no row".
pub open spec fn refused(q: Asked, sign: Sign, at: ByteSpan) -> Option<bool> {
    match sign {
        Sign::Legacy | Sign::NotIn => Some(false),
        Sign::EqAnycase | Sign::Not | Sign::Modified => Some(unsaid_so(q, sign_name(sign), at)),
        _ => None,
    }
}

// ---- Searches
/// "message contains it, ignoring letter case."
pub open spec fn searched(q: Asked, word: Text) -> bool {
    meets_one(
        q,
        means::Op::Contains,
        case_of(q, false),
        read(q, "message"@),
        seq![Value::Str(word)],
    )
}

/// "message matches the text as written, ignoring letter case."
pub open spec fn pattern_found(q: Asked, pattern: Text, at: ByteSpan) -> bool {
    if too_long(pattern) {
        unsaid_so(q, "matches"@, at)
    } else {
        meets_one(
            q,
            op_of(Sign::Matches(false)),
            case_of(q, false),
            read(q, "message"@),
            seq![Value::Str(pattern)],
        )
    }
}

/// Whether an expression is a field, a column or a literal by itself. A column whose name
/// begins with `$` is the lowering's own: the query writes a function there.
pub open spec fn is_word(of: Part) -> bool {
    match of.says {
        Says::Field(_) | Says::Literal(_) | Says::Refused => true,
        Says::Column(name, _) => !own(name@),
        _ => false,
    }
}

/// "A bare field, word or literal as a predicate": a search for its text. So is a name
/// that a command made: "read as a text search, not as a truthiness test".
pub open spec fn word_found(q: Asked, of: Part) -> bool {
    match of.says {
        Says::Field(name) | Says::Column(name, _) => searched(q, name@),
        Says::Literal(Literal::Text(word)) => searched(q, word@),
        Says::Literal(Literal::Number(_)) => searched(q, source_at(q.query, of.at)),
        _ => unsaid_so(q, source_at(q.query, of.at), of.at),
    }
}

// ---- Expressions
/// Whether an expression is a condition by itself, so that its value is true or false.
pub open spec fn is_condition(of: Part) -> bool {
    of.says is All || of.says is Not || of.says is Compare || of.says is Pattern
}

/// Whether the parts of an `or` are all conditions.
pub open spec fn all_conditions(of: Seq<Part>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_condition(#[trigger] of[i])
}

/// The value of an expression, a time being one: what only copies it, or compares it
/// with another time.
pub open spec fn kept(q: Asked, of: Part) -> Value
    decreases of, 3nat, 0nat,
{
    if is_condition(of) || (of.says matches Says::Any(parts) && all_conditions(parts@)) {
        Value::Bool(holds(q, of, false))
    } else {
        made(q, of)
    }
}

/// The value of an expression that is no condition by itself.
pub open spec fn made(q: Asked, of: Part) -> Value
    decreases of, 1nat, 0nat,
{
    let at = of.at;
    match of.says {
        Says::Any(_) => first_true(q, of, 0),
        Says::Minus(of) => negative(q, kind_of(*of), computed(q.env, kind_of(*of), kept(q, *of))),
        Says::Math(a, op, b) => math(
            q,
            side(*a),
            computed(q.env, kind_of(*a), kept(q, *a)),
            op,
            side(*b),
            computed(q.env, kind_of(*b), kept(q, *b)),
        ),
        Says::Choose(when, a, b) => if holds(q, *when, false) {
            computed(q.env, kind_of(*a), kept(q, *a))
        } else {
            computed(q.env, kind_of(*b), kept(q, *b))
        },
        Says::Call(f, name, args) => called(
            q,
            f,
            name@,
            args@,
            arguments(q, of),
            if args.len() == 2 {
                kept(q, args[0])
            } else {
                read(q, "timestamp"@)
            },
            at,
        ),
        Says::Path(of, keys) => under(
            q.env,
            computed(q.env, kind_of(*of), kept(q, *of)),
            keys@.map_values(|k: String| k@),
        ),
        Says::Field(name) => read(q, name@),
        Says::Column(name, _) => read_column(q, name@),
        Says::Element(name) => element(q, name@),
        // "No page says": the one, or the other.
        Says::Either(name, a, b) => if other(q, name@) {
            computed(q.env, kind_of(*b), kept(q, *b))
        } else {
            computed(q.env, kind_of(*a), kept(q, *a))
        },
        // "The function of one element applied to each."
        // A name that begins with `$` is the lowering's own: a box.
        Says::Over(does, of, name, asked) => if name@.len() > 0 && name@[0] == '$' {
            unsaid(q, "expression"@, at)
        } else {
            over_all(q, *asked, name@, does, computed(q.env, kind_of(*of), kept(q, *of)), at)
        },
        Says::Found(n) => if n < q.found.len() {
            q.found[n as int]
        } else {
            Value::Missing
        },
        Says::Literal(of) => match written(of) {
            Some(v) => v,
            None => unsaid(q, "number"@, at),
        },
        Says::Star => unsaid(q, "*"@, at),
        Says::Each(..) => unsaid(q, "any"@, at),
        Says::Shortcut | Says::Refused => unsaid(q, source_at(q.query, at), at),
        Says::Other(form) => unsaid(q, form_name(form), at),
        // A condition.
        _ => Value::Missing,
    }
}

/// What the function of one element makes of a list. "No page says" what `array_map`
/// gives where the function gives null for an element, nor whether `array_match_any` and
/// `array_match_all` of no list are null, or false.
pub open spec fn over_all(
    q: Asked,
    asked: Part,
    name: Text,
    does: Over,
    v: Value,
    at: ByteSpan,
) -> Value
    decreases asked, 5nat, 0nat,
{
    let all = listed(v);
    match does {
        Over::Map => if v is Missing {
            Value::Missing
        } else {
            let made = made_of_each(q, asked, name, all, all.len());
            if made.contains(Value::Missing) {
                unsaid(q, "array_map"@, at)
            } else {
                Value::List(made)
            }
        },
        Over::Filter => if v is Missing {
            Value::Missing
        } else {
            Value::List(chosen(all, said_of_each(q, asked, name, all, all.len())))
        },
        _ => if v is Missing {
            if other(q, "no-array"@) {
                Value::Bool(false)
            } else {
                Value::Missing
            }
        } else if does is Any {
            Value::Bool(said_of_each(q, asked, name, all, all.len()).contains(Value::Bool(true)))
        } else {
            Value::Bool(!said_of_each(q, asked, name, all, all.len()).contains(Value::Bool(false)))
        },
    }
}

/// The value of an expression for each of the first elements of a list, which stands
/// under the name of the function's parameter.
pub open spec fn made_of_each(
    q: Asked,
    asked: Part,
    name: Text,
    all: Seq<Value>,
    first: nat,
) -> Seq<Value>
    decreases asked, 4nat, first,
{
    if first == 0 {
        Seq::empty()
    } else {
        made_of_each(q, asked, name, all, (first - 1) as nat).push(
            computed(q.env, kind_of(asked), kept(with(q, name, all[first - 1]), asked)),
        )
    }
}

/// Whether an expression holds for each of them.
pub open spec fn said_of_each(
    q: Asked,
    asked: Part,
    name: Text,
    all: Seq<Value>,
    first: nat,
) -> Seq<Value>
    decreases asked, 4nat, first,
{
    if first == 0 {
        Seq::empty()
    } else {
        said_of_each(q, asked, name, all, (first - 1) as nat).push(
            Value::Bool(holds(with(q, name, all[first - 1]), asked, false)),
        )
    }
}

/// The values that the arguments of a call are computed with.
pub open spec fn arguments(q: Asked, of: Part) -> Seq<Value>
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::Call(_, _, args) => Seq::new(
            args@.len(),
            |i: int|
                if 0 <= i < args.len() {
                    computed(q.env, kind_of(args[i]), kept(q, args[i]))
                } else {
                    Value::Missing
                },
        ),
        _ => Seq::empty(),
    }
}

/// How many parts an `or` has.
pub open spec fn options(of: Part) -> nat {
    match of.says {
        Says::Any(parts) => parts@.len(),
        _ => 0,
    }
}

/// `a || b` as a value: the first of the parts from this one on that is true, else the
/// last.
pub open spec fn first_true(q: Asked, of: Part, from: nat) -> Value
    decreases of, 0nat, options(of) - from,
{
    match of.says {
        Says::Any(parts) => if from >= parts.len() {
            Value::Missing
        } else {
            let v = computed(q.env, kind_of(parts[from as int]), kept(q, parts[from as int]));
            if from + 1 == parts.len() || truthy(maybe_nan(parts[from as int]), v) {
                v
            } else {
                first_true(q, of, from + 1)
            }
        },
        _ => Value::Missing,
    }
}

/// The value of an expression that is computed with.
pub open spec fn value(q: Asked, of: Part) -> Value {
    computed(q.env, kind_of(of), kept(q, of))
}

/// Whether an event meets an expression. `alone` says whether a field or a literal by
/// itself is a search.
pub open spec fn holds(q: Asked, of: Part, alone: bool) -> bool
    decreases of, 2nat, 0nat,
{
    let at = of.at;
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> holds(q, #[trigger] parts@[i], alone),
        Says::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && holds(q, #[trigger] parts@[i], alone),
        Says::Not(of) => !holds(q, *of, alone),
        Says::Compare(of, sign, with) => {
            let v = match with {
                Against::Part(with) => kept(q, *with),
                Against::List(_) => Value::Missing,
            };
            match refused(q, sign, at) {
                Some(found) => found,
                None => match of.says {
                    // "any or all of the comparison of each."
                    Says::Each(true, fields) => forall|i: int|
                        0 <= i < fields.len() ==> meets(
                            q,
                            subject(#[trigger] fields[i], kept(q, fields[i])),
                            sign,
                            with,
                            v,
                            at,
                        ),
                    Says::Each(false, fields) => exists|i: int|
                        0 <= i < fields.len() && meets(
                            q,
                            subject(#[trigger] fields[i], kept(q, fields[i])),
                            sign,
                            with,
                            v,
                            at,
                        ),
                    Says::Shortcut => unsaid_so(q, source_at(q.query, of.at), at),
                    // "* contains or * matches: the test of every value of the row."
                    Says::Star => if sign is Contains || sign is Matches {
                        let all = Subject { v: everything(q), kind: None, own: false, nan: false };
                        meets(q, all, sign, with, v, at)
                    } else {
                        unsaid_so(q, "*"@, at)
                    },
                    _ => meets(q, subject(*of, kept(q, *of)), sign, with, v, at),
                },
            }
        },
        Says::Pattern(pattern) => pattern_found(q, pattern@, at),
        Says::Star | Says::Each(..) | Says::Shortcut | Says::Other(_) => one(made(q, of))
            == Value::Bool(true),
        _ => if alone && is_word(of) {
            word_found(q, of)
        } else {
            truthy(maybe_nan(of), computed(q.env, kind_of(of), made(q, of)))
        },
    }
}

} // verus!
