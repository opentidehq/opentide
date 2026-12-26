//! What a condition and a value of a CrowdStrike CQL (LogScale) query mean,
//! apart from their lowering: the answers of the profile
//! (`data/catalogs/cql/mir/*.toml`) and of LogScale's pages
//! (`library.humio.com/crowdstrike-query-language/`) as definitions.
//!
//! "Profile" in a comment quotes `profile.toml`, `operators.toml` or
//! `functions.toml`; a page is named by its file. There is no tenant to ask, so
//! nothing here is measured.
//!
//! A filter holds for a row or it does not: "`not` is two-valued" (profile,
//! "missing"). What no page says is one of two things. Where the profile leaves
//! it open, the environment says which candidate is taken. Where a form has no
//! meaning at all, it is a box: the vendor's answer.
//!
//! The functions that are not filters (`lower`, `format`, `replace`, …) are a
//! later part: [`call_value`] and [`call_kind`].
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{
    Arg, Asks, Call, Called, Compared, Expr, Filter, Given, Kind, Operand, Operator, Parameter,
    Pipeline, Regex, Sign, Stage, Step,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast, divide, modulo, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks as Matches, Piece, contains, decimal, digits_value, ends, fold, glob,
    is_number as writes_number, read_number, regex_matches, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, key, keys, leaves, listed, one, own,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Fraction, Kind as Cast, Quotient, Whole};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, says_so, second, there};

verus! {

// ---- What is asked
/// What a condition or a value is asked of.
pub ghost struct Asked {
    /// What LogScale does where its pages do not say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none.
    pub own: Map<Text, Text>,
    /// The text of the query.
    pub query: Text,
    /// When the query was issued: "`now()` is when the query was issued"
    /// (profile, "time").
    pub now: int,
    /// Where the window of the run starts; `None` when it has no start.
    pub start: Option<int>,
    /// Where it ends.
    pub end: Option<int>,
    /// The row's columns.
    pub row: Record,
    /// What the pipeline has made of the columns so far.
    pub cols: Layout,
    /// The value of each element a list function looks at, by the element's
    /// name in the scope.
    pub held: Map<Text, Value>,
}

/// What the pipeline has made of the columns. `made`, `numbers` and `lists`
/// have the names of a module's columns (see [`column_of`]).
pub ghost struct Layout {
    /// The columns the query wrote or dropped: read as they are.
    pub made: Set<Text>,
    /// Those of them that hold a number.
    pub numbers: Set<Text>,
    /// The columns that hold a list: the elements of an array of LogScale's,
    /// whose fields are `a[0]`, `a[1]`.
    pub lists: Set<Text>,
    /// Whether the rows are no longer the events of the search.
    pub changed: bool,
    /// Whether the query dropped `@timestamp`.
    pub no_time: bool,
    /// Where the event is as it was sent, which free text searches.
    pub event: Event,
    /// The names of the query that stand for the element a list function looks
    /// at, each with the element's name in the scope.
    pub elements: Map<Text, Text>,
    /// The same names, the outermost first.
    pub around: Seq<Text>,
}

/// Where the event is as it was sent. "Free-text filters operate on the fields
/// in the events that are present at the start of the pipeline" (syntax-filters).
pub ghost enum Event {
    /// It is the row.
    Row,
    /// The column `$event` keeps its values.
    Kept,
    /// Nowhere.
    Lost,
}

/// How deep filters, expressions and branches may be in each other before a
/// module has a box. A limit of ours, not LogScale's.
pub const DEPTH: u64 = 16;

/// How many elements of an array of the event are looked at: "the module reads
/// its first 16 elements" (`functions.toml`, `array:contains`). A limit of
/// ours, not LogScale's.
pub const ELEMENTS: u64 = 16;

/// How much deeper one may still go: the measure of the recursion.
pub open spec fn room(depth: nat) -> nat {
    if depth < DEPTH {
        (DEPTH - depth) as nat
    } else {
        0
    }
}

// ---- What is left open, and boxes
/// The name of what the profile leaves open.
pub open spec fn open_name(name: Text) -> Text {
    "cql:"@ + name
}

/// Whether the second candidate of an open value is taken. The candidates are
/// taken to stand in the order in which the profile's reason names them.
pub open spec fn other(q: Asked, name: Text) -> bool {
    second(q.env, open_name(name))
}

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// What a box of a form is told: the event, the text of the form, and the
/// elements that are looked at.
pub open spec fn form_args(q: Asked, at: ByteSpan) -> Seq<Value> {
    seq![Value::Map(visible(q.row)), Value::Str(source_at(q.query, at))] + q.cols.around.map_values(
        |name: Text| field(q, name),
    )
}

/// "A box": a form that no page gives a meaning. Whether it holds is for
/// LogScale to say, from the event and the form.
pub open spec fn unsaid(q: Asked, name: Text, at: ByteSpan) -> bool {
    says_so(q.env, name, form_args(q, at))
}

/// The same of a value. One that fails gives none: "a function that fails on an
/// event sets no field".
pub open spec fn unsaid_value(q: Asked, name: Text, at: ByteSpan) -> Value {
    one(answer(q.env, name, form_args(q, at)))
}

// ---- Fields
/// The column a module has for a field: a module's own columns begin with `$`,
/// so a field of the query whose name begins with `$` has one more.
pub open spec fn column_of(name: Text) -> Text {
    doubled(name)
}

/// A column of the row.
pub open spec fn read(q: Asked, at: Text) -> Value {
    one(column(Value::Map(q.row), at))
}

/// "`@timestamp` is the event's time in milliseconds since the epoch" (profile,
/// "time").
pub open spec fn millis(time: Value) -> Value {
    cast(time, Cast::Int, Some(1_000_000int), Fraction::Floor)
}

/// Where the last `[` of a name is; -1 where it has none.
pub open spec fn last_open(name: Text) -> int
    decreases name.len(),
{
    if name.len() == 0 {
        -1
    } else if name.last() == '[' {
        name.len() - 1
    } else {
        last_open(name.drop_last())
    }
}

/// The list that a name such as `a[2]` is in: `a`, where that column is one.
pub open spec fn list_of(q: Asked, name: Text) -> Option<Text> {
    let at = last_open(name);
    if 0 <= at && q.cols.lists.contains(column_of(name.take(at))) {
        Some(name.take(at))
    } else {
        None
    }
}

/// The number between the last `[` and the `]` that ends a name.
pub open spec fn index_of(name: Text) -> Option<nat> {
    let at = last_open(name);
    let digits = name.subrange(at + 1, name.len() - 1);
    if 0 <= at < name.len() - 1 && name.last() == ']' && digits.len() > 0 && (forall|i: int|
        0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9') {
        Some(digits_value(digits))
    } else {
        None
    }
}

/// An element of a list column.
pub open spec fn item(q: Asked, list: Text, at: nat) -> Value {
    one(get(column(Value::Map(q.row), column_of(list)), Value::Int(at as int)))
}

/// What a field of LogScale's holds: "a field holds one string" (profile,
/// "lists").
pub open spec fn field(q: Asked, name: Text) -> Value {
    if q.cols.elements.contains_key(name) {
        let element = q.cols.elements[name];
        if q.held.contains_key(element) {
            one(q.held[element])
        } else {
            Value::Missing
        }
    } else if list_of(q, name) is Some {
        match index_of(name) {
            Some(at) => item(q, list_of(q, name)->0, at),
            None => Value::Missing,
        }
    } else if q.cols.lists.contains(column_of(name)) {
        Value::Missing
    } else if q.cols.made.contains(column_of(name)) {
        read(q, column_of(name))
    } else if name == "@timestamp"@ {
        if q.cols.no_time {
            Value::Missing
        } else {
            millis(read(q, "$time"@))
        }
    } else if name == "@ingesttimestamp"@ && !q.cols.changed {
        millis(read(q, "$arrived"@))
    } else if name == "@id"@ && !q.cols.changed {
        read(q, "$id"@)
    } else {
        read(q, column_of(name))
    }
}

/// Whether a field is known to hold a number.
pub open spec fn is_number(q: Asked, name: Text) -> bool {
    !q.cols.elements.contains_key(name) && list_of(q, name) is None && !q.cols.lists.contains(
        column_of(name),
    ) && (q.cols.numbers.contains(column_of(name)) || (!q.cols.made.contains(column_of(name)) && ((
    name == "@timestamp"@ && !q.cols.no_time) || (name == "@ingesttimestamp"@ && !q.cols.changed))))
}

// ---- Texts and patterns
/// Whether a text is `*` alone or several, or nothing. "`""`, `***`, and `"***"`
/// are all equivalent" (syntax-grammar-guide-subset).
pub open spec fn all_stars(p: Text) -> bool {
    forall|i: int| 0 <= i < p.len() ==> #[trigger] p[i] == '*'
}

/// "A pattern's `*` is any run of characters and cannot be escaped" (profile,
/// "fields"). Nothing else in it is special.
pub open spec fn pieces(p: Text, case: Case) -> Seq<Piece> {
    p.map_values(
        |c: char|
            if c == '*' {
                Piece::Run
            } else {
                Piece::Is(fold(case, seq![c]))
            },
    )
}

/// A pattern that is not anchored "is equivalent to having `*` prepended and
/// appended" (syntax-grammar-guide-subset).
pub open spec fn anywhere(p: Text) -> Text {
    seq!['*'] + p + seq!['*']
}

/// Whether the text of a value matches the whole pattern.
pub open spec fn text_matches(v: Value, p: Text, case: Case) -> bool {
    as_text(v) matches Some(s) && glob(fold(case, s), pieces(p, case))
}

/// The case of `ignoreCase`: "No page says whether ignoring case folds only A to
/// Z or all of Unicode" (profile, `ignore_case`).
pub open spec fn ignoring(q: Asked, ignore: bool) -> Case {
    if !ignore {
        Case::Exact
    } else if other(q, "ignore_case"@) {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// The dialect a pattern is read in. LogScale's is "similar … to Perl,
/// JavaScript, and re2" (syntax-regex), and no page or profile names one of the
/// module's dialects for it.
pub open spec fn dialect() -> Dialect {
    Dialect::Pcre
}

/// The flags of LogScale's: `i`, `m`, `d`, `g` and `F` (syntax-regex-flags).
pub open spec fn known_flags(flags: Text) -> bool {
    forall|i: int|
        0 <= i < flags.len() ==> {
            let c = #[trigger] flags[i];
            c == 'i' || c == 'm' || c == 'd' || c == 'g' || c == 'F'
        }
}

/// Whether there is an `i`: "a regular expression is [case-sensitive] too unless
/// it has the `i` flag" (profile, "letter case").
pub open spec fn regex_case(q: Asked, flags: Text) -> Case {
    if !flags.contains('i') {
        Case::Exact
    } else if other(q, "regex_case"@) {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// The module's flags: `d` lets `.` match a newline, its `s`; `m` makes `^` and
/// `$` match at lines. `g` and `F` do not change whether there is a match.
pub open spec fn module_flags(flags: Text) -> Text {
    (if flags.contains('d') {
        seq!['s']
    } else {
        Seq::empty()
    }) + (if flags.contains('m') {
        seq!['m']
    } else {
        Seq::empty()
    })
}

/// Whether a regular expression has a match anywhere in the text of a value:
/// "Regular expressions are not anchored by default" (syntax-operators). One that
/// a module does not read finds nothing here; it is a box in the end.
pub open spec fn found(q: Asked, v: Value, pattern: Text, flags: Text) -> bool {
    as_text(v) matches Some(s) && (regex_matches(
        dialect(),
        pattern,
        module_flags(flags),
        regex_case(q, flags),
        Matches::Part,
        s,
    ) matches Some(of) && of.len() > 0)
}

// ---- Parameters
/// What a parameter stands for in a filter: "`*` where a filter or a function
/// takes it; open where it has a default" (`operators.toml`, `parameter`). "A
/// saved search uses the parameter's default, and a query in the UI ignores it
/// and uses `*`" (profile, `parameter_default`).
pub open spec fn parameter_text(q: Asked, p: Parameter) -> Text {
    match p.default {
        Some(of) => if other(q, "parameter_default"@) {
            "*"@
        } else {
            of@
        },
        None => "*"@,
    }
}

/// The same where a number is needed: "open … where a number is needed". "A
/// parameter's value is given when the query runs" (profile, `parameter_value`).
pub open spec fn needed_number(q: Asked, p: Parameter) -> Value {
    if writes_number(parameter_text(q, p)) {
        Value::Str(parameter_text(q, p))
    } else {
        (q.env.opened)(open_name("parameter_value"@)).value
    }
}

// ---- Comparisons
/// Whether two values are numbers, and the same one.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    number(a) matches Some(x) && (number(b) matches Some(y) && key(x) == key(y))
}

/// Whether two values have the same text.
pub open spec fn same_text(a: Value, b: Value) -> bool {
    as_text(a) matches Some(x) && (as_text(b) matches Some(y) && x == y)
}

/// The order of two values: "`<`, `<=`, `>`, `>=` … read numbers; a value that
/// is none gives no result" (profile, "conversion").
pub open spec fn ordered(sign: Sign, a: Value, b: Value) -> Value {
    match (number(a), number(b)) {
        (Some(x), Some(y)) => {
            let stands = keys(key(x), key(y));
            Value::Bool(
                match sign {
                    Sign::Lt => stands is Before,
                    Sign::Le => !(stands is After),
                    Sign::Gt => stands is After,
                    _ => !(stands is Before),
                },
            )
        },
        _ => Value::Missing,
    }
}

/// `field = pattern`. A pattern of stars alone asks only that the field is there
/// (syntax-grammar-guide-subset). "The operators page says that `=` compares
/// numbers as numbers, the grammar that it matches a text pattern, so a literal
/// that reads as a number makes `=` and `!=` open" (profile, "conversion").
/// Else the whole value matches, case and all.
pub open spec fn equals(q: Asked, v: Value, p: Text) -> bool {
    if p.len() > 0 && all_stars(p) {
        there(v)
    } else if writes_number(p) && !other(q, "number_equality"@) {
        same_number(v, Value::Str(p))
    } else {
        text_matches(v, p, Case::Exact)
    }
}

/// A field compared with a text. "If a specified field is not present in an
/// event, the comparison always fails unless it is `!=`" (syntax-operators).
/// `like` "filters for fields containing the string".
pub open spec fn text_filter(q: Asked, name: Text, sign: Sign, p: Text) -> bool {
    let v = field(q, name);
    match sign {
        Sign::Eq => equals(q, v, p),
        Sign::Ne => !equals(q, v, p),
        Sign::Like => text_matches(v, anywhere(p), Case::Exact),
        _ => ordered(sign, v, Value::Str(p)) == Value::Bool(true),
    }
}

/// `field = /regex/`: "the only specified field" (syntax-filters).
pub open spec fn regex_filter(q: Asked, name: Text, sign: Sign, r: Regex, at: ByteSpan) -> bool {
    if !known_flags(r.flags@) {
        unsaid(q, "flags"@, at)
    } else {
        match sign {
            Sign::Eq | Sign::Like => found(q, field(q, name), r.pattern@, r.flags@),
            Sign::Ne => !found(q, field(q, name), r.pattern@, r.flags@),
            _ => unsaid(q, "order"@, at),
        }
    }
}

/// `field = value`.
pub open spec fn compared(q: Asked, of: Compared, at: ByteSpan) -> bool {
    match of.field {
        // A regular expression or a parameter in the place of a field: the
        // grammar has a name there.
        None => unsaid(q, "field"@, at),
        Some(name) => match of.value {
            Operand::Text(p) => text_filter(q, name@, of.sign, p@),
            Operand::Regex(r) => regex_filter(q, name@, of.sign, r, at),
            Operand::Parameter(p) => match of.sign {
                Sign::Eq | Sign::Ne | Sign::Like => text_filter(
                    q,
                    name@,
                    of.sign,
                    parameter_text(q, p),
                ),
                _ => ordered(of.sign, field(q, name@), needed_number(q, p)) == Value::Bool(true),
            },
        },
    }
}

// ---- Free text
/// The values of the event that free text reads. "A free-text search reads the
/// event as it was before the pipeline: every field but `@id`, `@timestamp`,
/// `@ingesttimestamp` and the tags. A module cannot leave the tags out of a
/// search of the row, so it reads them though the vendor does not" (profile,
/// "fields"). The other `@` fields, `@rawstring` among them, are read.
pub open spec fn sent(q: Asked) -> Option<Seq<Value>> {
    match q.cols.event {
        Event::Row => Some(leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0))))),
        Event::Kept => Some(listed(read(q, "$event"@))),
        Event::Lost => None,
    }
}

/// Whether the text of one of some values matches a pattern.
pub open spec fn some_matches(values: Seq<Value>, p: Text, case: Case) -> bool {
    exists|i: int| 0 <= i < values.len() && text_matches(#[trigger] values[i], p, case)
}

/// Whether one of them has a match of a regular expression.
pub open spec fn some_found(q: Asked, values: Seq<Value>, r: Regex) -> bool {
    exists|i: int| 0 <= i < values.len() && found(q, #[trigger] values[i], r.pattern@, r.flags@)
}

/// Free text: some value of the event contains it. "No operator cuts text into
/// words: a free-text term is a substring of a value" (profile, "words").
pub open spec fn free_text(q: Asked, p: Text, case: Case, at: ByteSpan) -> bool {
    // "The FreeTextPattern `*` is equivalent to `true` … even one without any
    // fields" (syntax-grammar-guide-subset).
    all_stars(p) || match sent(q) {
        Some(values) => some_matches(values, anywhere(p), case),
        None => unsaid(q, "lost_event"@, at),
    }
}

/// A search that names no field.
pub open spec fn free(q: Asked, of: Operand, at: ByteSpan) -> bool {
    match of {
        Operand::Text(p) => free_text(q, p@, Case::Exact, at),
        Operand::Parameter(p) => free_text(q, parameter_text(q, p), Case::Exact, at),
        // "A free regex looks in any field".
        Operand::Regex(r) => if !known_flags(r.flags@) {
            unsaid(q, "flags"@, at)
        } else {
            match sent(q) {
                Some(values) => some_found(q, values, r),
                None => unsaid(q, "lost_event"@, at),
            }
        },
    }
}

// ---- Filters
/// Whether a filter holds for the row.
pub open spec fn holds(q: Asked, filter: Filter, depth: nat) -> bool
    decreases room(depth), 6nat, 0nat,
{
    if depth >= DEPTH {
        unsaid(q, "deep"@, filter.at)
    } else {
        match filter.is {
            // "OR binds closer than AND" (syntax-operators): the tree has it so.
            Asks::And(of) => forall|i: int|
                0 <= i < of@.len() ==> holds(q, #[trigger] of@[i], depth + 1),
            Asks::Or(of) => exists|i: int|
                0 <= i < of@.len() && holds(q, #[trigger] of@[i], depth + 1),
            // "`not` is two-valued: `not (f = *)` finds the events without `f`."
            // A `not` counts twice towards our limit.
            Asks::Not(of) => !holds(q, *of, depth + 2),
            Asks::Field(of) => compared(q, of, filter.at),
            Asks::Free(of) => free(q, of, filter.at),
            Asks::Bool(of) => of,
            Asks::Deep => unsaid(q, "deep"@, filter.at),
            Asks::Broken => unsaid(q, "broken"@, filter.at),
        }
    }
}

// ---- Expressions
/// What is known of a value before there is a row.
pub ghost enum Ty {
    /// A text that the query writes.
    Str,
    /// A number.
    Num,
    /// `true` or `false`.
    Bool,
    /// Anything.
    Any,
}

/// What an operator gives.
pub open spec fn gives(op: Operator) -> Ty {
    match op {
        Operator::Add
        | Operator::Subtract
        | Operator::Multiply
        | Operator::Divide
        | Operator::Modulo => Ty::Num,
        Operator::Link => Ty::Any,
        _ => Ty::Bool,
    }
}

/// Whether an operator reads both sides as numbers.
pub open spec fn reads_numbers(op: Operator) -> bool {
    !(op is Eq || op is Ne || op is Link)
}

/// What is statically known of an expression.
pub open spec fn kind(q: Asked, expr: Expr) -> Ty
    decreases expr,
{
    match expr.is {
        Kind::Text(_) => Ty::Str,
        Kind::Number(_) | Kind::Signed(_) | Kind::Minus(_) => Ty::Num,
        Kind::Bool(..) | Kind::Not(_) => Ty::Bool,
        Kind::Name(name) => if is_number(q, name@) {
            Ty::Num
        } else {
            Ty::Any
        },
        Kind::Paren(of) => match of.is {
            Given::Expr(x) => kind(q, x),
            _ => Ty::Any,
        },
        Kind::Binary(_, ops) => if ops@.len() > 0 {
            gives(ops@.last())
        } else {
            Ty::Any
        },
        Kind::Call(call) => if is_filter(call.name@) {
            Ty::Bool
        } else {
            call_kind(q, call)
        },
        _ => Ty::Any,
    }
}

/// The value of a number the query writes; its text where it is none.
pub open spec fn written_number(raw: Text) -> Value {
    match read_number(raw) {
        Some(v) => v,
        None => Value::Str(raw),
    }
}

/// "The strings "true" and "false" and the bare words true and false are
/// interpreted as boolean values in expression contexts" (syntax-expressions).
pub open spec fn boolean(v: Value) -> Option<bool> {
    if as_text(v) == Some("true"@) {
        Some(true)
    } else if as_text(v) == Some("false"@) {
        Some(false)
    } else {
        None
    }
}

/// `!v`: "the logical negation of a boolean value, or whether a numerical value
/// is equal to 0. If the value is neither …, the result is null"
/// (syntax-expressions).
pub open spec fn negation(v: Value) -> Value {
    match boolean(v) {
        Some(b) => Value::Bool(!b),
        None => match number(v) {
            Some(n) => Value::Bool(key(n) == key(Value::Int(0))),
            None => Value::Missing,
        },
    }
}

/// `a == b`. A text that the query writes is compared as a text, a number as a
/// number: ""a" == 2 … result is false" (syntax-expressions). Of two fields "the
/// documentation does not say whether `==` … compares them as numbers or as
/// text" (profile, `expression_equality`): as numbers where both read as
/// numbers, or as texts.
pub open spec fn equal(q: Asked, a: Value, ka: Ty, b: Value, kb: Ty) -> bool {
    if ka is Str || kb is Str {
        same_text(a, b)
    } else if ka is Num || kb is Num {
        same_number(a, b)
    } else if ka is Bool || kb is Bool {
        same_text(a, b)
    } else if !other(q, "expression_equality"@) && number(a) is Some && number(b) is Some {
        same_number(a, b)
    } else {
        same_text(a, b)
    }
}

/// Two values under an operator. `==`, `!=` "produce true or false … if both
/// values are non-null"; an order or a calculation of what is no number gives
/// null (syntax-expressions). "A quotient is not cut to a whole number"; "No
/// page says which sign `%` gives for a negative number" (profile,
/// `remainder_sign`). `<=>` is no operator on values.
pub open spec fn applied(q: Asked, op: Operator, a: Value, ka: Ty, b: Value, kb: Ty) -> Value {
    match op {
        Operator::Add => arithmetic(Operation::Add, a, b),
        Operator::Subtract => arithmetic(Operation::Subtract, a, b),
        Operator::Multiply => arithmetic(Operation::Multiply, a, b),
        Operator::Divide => divide(a, b, Quotient::Real),
        Operator::Modulo => modulo(
            a,
            b,
            if other(q, "remainder_sign"@) {
                Whole::Floor
            } else {
                Whole::Truncate
            },
        ),
        Operator::Eq => if there(a) && there(b) {
            Value::Bool(equal(q, a, ka, b, kb))
        } else {
            Value::Missing
        },
        Operator::Ne => if there(a) && there(b) {
            Value::Bool(!equal(q, a, ka, b, kb))
        } else {
            Value::Missing
        },
        Operator::Lt => ordered(Sign::Lt, a, b),
        Operator::Le => ordered(Sign::Le, a, b),
        Operator::Gt => ordered(Sign::Gt, a, b),
        Operator::Ge => ordered(Sign::Ge, a, b),
        Operator::Link => Value::Missing,
    }
}

/// The value of an expression.
pub open spec fn value(q: Asked, expr: Expr, depth: nat) -> Value
    decreases room(depth), 4nat, 0nat,
{
    if depth >= DEPTH {
        unsaid_value(q, "deep"@, expr.at)
    } else {
        match expr.is {
            Kind::Text(s) => Value::Str(s@),
            Kind::Number(s) => written_number(s@),
            Kind::Signed(s) => written_number(s@),
            Kind::Bool(b, _) => Value::Bool(b),
            // A pattern in the place of a field names no one field.
            Kind::Name(name) => if name@.contains('*') {
                unsaid_value(q, "pattern"@, expr.at)
            } else {
                field(q, name@)
            },
            Kind::Paren(of) => arg_value(q, *of, depth + 1),
            Kind::Minus(of) => arithmetic(
                Operation::Subtract,
                Value::Int(0),
                numeric(q, *of, depth + 1),
            ),
            // A `!` counts twice towards our limit, as `not` does.
            Kind::Not(of) => negation(value(q, *of, depth + 2)),
            Kind::Binary(parts, ops) => if ops@.contains(Operator::Link) {
                unsaid_value(q, "link"@, expr.at)
            } else if ops@.len() > 0 && parts@.len() == ops@.len() + 1 {
                folded(q, parts@, ops@, ops@.len(), depth)
            } else {
                unsaid_value(q, "broken"@, expr.at)
            },
            // "Filter functions … evaluate to … true or false"
            // (syntax-expressions).
            Kind::Call(call) => if is_filter(call.name@) {
                Value::Bool(
                    filtered(
                        q,
                        call.name@,
                        args_of(call),
                        call.stray,
                        call.negated,
                        call.at,
                        depth,
                    ),
                )
            } else {
                call_value(q, call, depth)
            },
            Kind::Parameter(p) => Value::Str(parameter_text(q, p)),
            Kind::Array(_) | Kind::Subquery(_) | Kind::Named(..) => unsaid_value(
                q,
                "expression"@,
                expr.at,
            ),
            Kind::Deep => unsaid_value(q, "deep"@, expr.at),
            Kind::Broken => unsaid_value(q, "broken"@, expr.at),
        }
    }
}

/// The value of an operand that has to be a number.
pub open spec fn numeric(q: Asked, expr: Expr, depth: nat) -> Value
    decreases room(depth), 5nat, 0nat,
{
    match expr.is {
        Kind::Parameter(p) if depth < DEPTH => needed_number(q, p),
        _ => value(q, expr, depth),
    }
}

/// The first `n + 1` parts of `a + b - c`, from the left. `depth` is that of the
/// whole, each part one deeper.
pub open spec fn folded(q: Asked, parts: Seq<Expr>, ops: Seq<Operator>, n: nat, depth: nat) -> Value
    decreases room(depth), 3nat, n,
{
    if depth >= DEPTH || n == 0 || n > ops.len() || n >= parts.len() {
        Value::Missing
    } else {
        let op = ops[n - 1];
        let a = if n > 1 {
            folded(q, parts, ops, (n - 1) as nat, depth)
        } else if reads_numbers(op) {
            numeric(q, parts[0], depth + 1)
        } else {
            value(q, parts[0], depth + 1)
        };
        let ka = if n > 1 {
            gives(ops[n - 2])
        } else {
            kind(q, parts[0])
        };
        let b = if reads_numbers(op) {
            numeric(q, parts[n as int], depth + 1)
        } else {
            value(q, parts[n as int], depth + 1)
        };
        applied(q, op, a, ka, b, kind(q, parts[n as int]))
    }
}

/// Whether an expression holds as a condition: `test()` "evaluates an arbitrary
/// expression as a boolean value and filters events when the expression returns
/// true" (functions-test).
///
/// A `!` before a comparison turns whether it holds, so `!(a == 1)` holds where
/// `a` is missing: the case "a bang negates a test" (`hand`) asks so of `>`, and
/// syntax-expressions says that the value of `!` is then null, which is what
/// [`value`] says.
pub open spec fn truth(q: Asked, expr: Expr, depth: nat) -> bool
    decreases room(depth), 5nat, 0nat,
{
    if depth >= DEPTH {
        unsaid(q, "deep"@, expr.at)
    } else {
        match expr.is {
            Kind::Paren(of) => match of.is {
                Given::Expr(x) => truth(q, x, depth + 1),
                _ => boolean(value(q, expr, depth)) == Some(true),
            },
            Kind::Not(of) => if kind(q, *of) is Bool {
                !truth(q, *of, depth + 2)
            } else {
                boolean(value(q, expr, depth)) == Some(true)
            },
            _ => boolean(value(q, expr, depth)) == Some(true),
        }
    }
}

// ---- Values that are no filters
/// The value of a function that is no filter. These follow in a later part.
pub uninterp spec fn call_value(q: Asked, call: Call, depth: nat) -> Value;

/// What is known of it. This follows with [`call_value`].
pub uninterp spec fn call_kind(q: Asked, call: Call) -> Ty;

// ---- Arguments
/// The arguments of a call, each with the name of its parameter.
pub open spec fn args_of(call: Call) -> Seq<(Text, Arg)> {
    call.args@.map_values(|p: (String, Arg)| (p.0@, p.1))
}

/// The value of an argument, as a box is told it: that of `[…]` is the list of
/// its items' values.
pub open spec fn arg_value(q: Asked, arg: Arg, depth: nat) -> Value
    decreases room(depth), 6nat, 0nat,
{
    if depth >= DEPTH {
        unsaid_value(q, "deep"@, arg.at)
    } else {
        match arg.is {
            Given::Expr(x) => match x.is {
                Kind::Array(of) => Value::List(
                    Seq::new(
                        of@.len(),
                        |i: int|
                            if 0 <= i < of@.len() {
                                arg_value(q, of@[i], depth + 1)
                            } else {
                                Value::Missing
                            },
                    ),
                ),
                _ => value(q, x, depth),
            },
            Given::With(x, _) => value(q, x, depth),
            Given::Word(_, s) => Value::Str(s@),
            Given::Assign(of) => value(q, *of.value, depth),
        }
    }
}

/// The value of an argument that is an expression: there "unquoted strings are
/// interpreted as field names" (functions-test), but for a number, `true` and
/// `false`.
pub open spec fn expr_arg(q: Asked, arg: Arg, depth: nat) -> Value
    decreases room(depth), 7nat, 0nat,
{
    match arg.is {
        Given::Word(raw, s) => if depth >= DEPTH {
            unsaid_value(q, "deep"@, arg.at)
        } else if writes_number(raw@) {
            written_number(raw@)
        } else if raw@ == "true"@ {
            Value::Bool(true)
        } else if raw@ == "false"@ {
            Value::Bool(false)
        } else {
            field(q, s@)
        },
        _ => arg_value(q, arg, depth),
    }
}

/// The same as a condition.
pub open spec fn arg_truth(q: Asked, arg: Arg, depth: nat) -> bool
    decreases room(depth), 8nat, 0nat,
{
    match arg.is {
        Given::Expr(x) => truth(q, x, depth),
        _ => boolean(expr_arg(q, arg, depth)) == Some(true),
    }
}

/// The text of an argument that is a literal; none where it is not.
pub open spec fn literal(q: Asked, arg: Arg) -> Option<Text> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Text(s) => Some(s@),
            Kind::Number(s) => Some(s@),
            Kind::Signed(s) => Some(s@),
            Kind::Name(s) => Some(s@),
            Kind::Bool(_, raw) => Some(raw@),
            Kind::Parameter(p) => Some(parameter_text(q, p)),
            _ => None,
        },
        Given::Word(_, s) => Some(s@),
        _ => None,
    }
}

/// The argument of a parameter.
pub open spec fn argument(args: Seq<(Text, Arg)>, name: Text) -> Option<Arg>
    decreases args.len(),
{
    if args.len() == 0 {
        None
    } else if args[0].0 == name {
        Some(args[0].1)
    } else {
        argument(args.skip(1), name)
    }
}

/// The literal of a parameter's argument; none where there is none.
pub open spec fn literal_of(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> Option<Text> {
    match argument(args, name) {
        Some(arg) => literal(q, arg),
        None => None,
    }
}

/// A boolean parameter, with what it is when left out; none where the argument
/// is neither `true` nor `false`.
pub open spec fn flag(q: Asked, args: Seq<(Text, Arg)>, name: Text, left_out: bool) -> Option<
    bool,
> {
    match argument(args, name) {
        None => Some(left_out),
        Some(arg) => if literal(q, arg) == Some("true"@) {
            Some(true)
        } else if literal(q, arg) == Some("false"@) {
            Some(false)
        } else {
            None
        },
    }
}

/// A name without the backticks around it, with which a query quotes a field.
pub open spec fn unticked(name: Text) -> Text {
    if name.len() >= 2 && name[0] == '`' && name.last() == '`' {
        name.subrange(1, name.len() - 1)
    } else {
        name
    }
}

/// The field that an argument names. A parameter names one only by its default.
pub open spec fn field_named(q: Asked, arg: Arg) -> Option<Text> {
    let written = match literal(q, arg) {
        Some(s) => Some(unticked(s)),
        None => None,
    };
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Parameter(p) => match p.default {
                Some(of) => if other(q, "parameter_default"@) {
                    None
                } else {
                    Some(unticked(of@))
                },
                None => None,
            },
            _ => written,
        },
        _ => written,
    }
}

/// The field of a parameter's argument.
pub open spec fn field_of(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> Option<Text> {
    match argument(args, name) {
        Some(arg) => field_named(q, arg),
        None => None,
    }
}

/// The items of an argument: those of `[…]`, or itself.
pub open spec fn items_of(arg: Arg) -> Seq<Arg> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Array(of) => of@,
            _ => seq![arg],
        },
        _ => seq![arg],
    }
}

/// Whether an argument is `[…]`.
pub open spec fn is_array(arg: Arg) -> bool {
    arg.is matches Given::Expr(x) && x.is is Array
}

/// Whether each of some arguments is a literal.
pub open spec fn literals(q: Asked, of: Seq<Arg>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> literal(q, #[trigger] of[i]) is Some
}

/// Whether each of some arguments names a field.
pub open spec fn fields(q: Asked, of: Seq<Arg>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> field_named(q, #[trigger] of[i]) is Some
}

// ---- Arrays
/// The array that an argument such as `"a[]"` names (syntax-array).
pub open spec fn array_name(q: Asked, args: Seq<(Text, Arg)>) -> Option<Text> {
    match literal_of(q, args, "array"@) {
        Some(s) => if s.len() >= 2 && s[s.len() - 2] == '[' && s.last() == ']' {
            Some(unticked(s.take(s.len() - 2)))
        } else {
            None
        },
        None => None,
    }
}

/// The field of an array's element: `a[0]`, `a[1]`.
pub open spec fn element_field(array: Text, at: int) -> Text {
    array + seq!['['] + decimal(at as nat) + seq![']']
}

/// The element of an array at a place; none past its end. An array that the
/// query made is a list. One of the event's fields "ends at its first gap"
/// (`functions.toml`, `array:contains`), and its first [`ELEMENTS`] are read.
pub open spec fn element(q: Asked, array: Text, at: int) -> Option<Value> {
    if q.cols.lists.contains(column_of(array)) {
        let items = listed(column(Value::Map(q.row), column_of(array)));
        if 0 <= at < items.len() && there(items[at]) {
            Some(one(items[at]))
        } else {
            None
        }
    } else if 0 <= at < ELEMENTS && (forall|j: int|
        0 <= j <= at ==> there(field(q, #[trigger] element_field(array, j)))) {
        Some(field(q, element_field(array, at)))
    } else {
        None
    }
}

/// The name an element has in the scope: the query's own name for it.
pub open spec fn element_name(var: Text) -> Text {
    var
}

/// What is asked inside a list function that looks at one element, by the name
/// the query gives it.
pub open spec fn bound(q: Asked, var: Text, v: Value) -> Asked {
    Asked {
        cols: Layout {
            elements: q.cols.elements.insert(var, element_name(var)),
            around: q.cols.around.push(var),
            ..q.cols
        },
        held: q.held.insert(element_name(var), v),
        ..q
    }
}

// ---- The functions that are filters
/// Whether a function is one of the filters said here.
pub open spec fn is_filter(name: Text) -> bool {
    name == "test"@ || name == "in"@ || name == "wildcard"@ || name == "cidr"@ || name
        == "text:contains"@ || name == "text:startsWith"@ || name == "text:endsWith"@ || name
        == "regex"@ || name == "array:contains"@ || name == "array:regex"@ || name
        == "array:exists"@
}

/// Whether a function has a parameter: the catalogue's names.
pub open spec fn is_parameter(name: Text, of: Text) -> bool {
    if name == "test"@ {
        of == "expression"@
    } else if name == "in"@ {
        of == "field"@ || of == "values"@ || of == "ignoreCase"@
    } else if name == "wildcard"@ {
        of == "pattern"@ || of == "field"@ || of == "ignoreCase"@ || of
            == "includeEverythingOnAsterisk"@
    } else if name == "cidr"@ {
        of == "field"@ || of == "subnet"@ || of == "column"@ || of == "file"@ || of == "negate"@
    } else if name == "text:contains"@ || name == "text:startsWith"@ || name == "text:endsWith"@ {
        of == "string"@ || of == "substring"@
    } else if name == "regex"@ {
        of == "regex"@ || of == "field"@ || of == "flags"@ || of == "limit"@ || of == "repeat"@
            || of == "strict"@
    } else if name == "array:contains"@ {
        of == "array"@ || of == "value"@
    } else if name == "array:regex"@ {
        of == "array"@ || of == "regex"@ || of == "flags"@
    } else {
        name == "array:exists"@ && (of == "array"@ || of == "condition"@ || of == "var"@)
    }
}

/// Whether the arguments of a call are its filter's: each of a parameter it has,
/// and none twice.
pub open spec fn binds(name: Text, args: Seq<(Text, Arg)>) -> bool {
    &&& is_filter(name)
    &&& forall|i: int| 0 <= i < args.len() ==> is_parameter(name, (#[trigger] args[i]).0)
    &&& forall|i: int, j: int|
        0 <= i < j < args.len() ==> (#[trigger] args[i]).0 != (#[trigger] args[j]).0
}

/// `in()` "may be used to select events in which the given field contains
/// particular values … Only one match is required. Values can contain
/// wildcards" (functions-in). Each is a pattern of the whole value, and "even
/// though only one value is given, you have to include the square-brackets".
pub open spec fn in_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    match (
        field_of(q, args, "field"@),
        argument(args, "values"@),
        flag(q, args, "ignoreCase"@, false),
    ) {
        (Some(name), Some(values), Some(ignore)) => {
            let of = items_of(values);
            if is_array(values) && literals(q, of) {
                let case = ignoring(q, ignore);
                Some(
                    exists|i: int|
                        0 <= i < of.len() && text_matches(
                            field(q, name),
                            literal(q, #[trigger] of[i])->0,
                            case,
                        ),
                )
            } else {
                None
            }
        },
        _ => None,
    }
}

/// `wildcard()` (functions-wildcard): without a field, `*<pattern>*` on "the
/// entire, original, unmodified event"; with fields, "`field1=<pattern> OR
/// field2=<pattern>`". With `includeEverythingOnAsterisk` and the pattern `*`,
/// every event.
pub open spec fn wildcard_said(q: Asked, args: Seq<(Text, Arg)>, at: ByteSpan) -> Option<bool> {
    match (
        literal_of(q, args, "pattern"@),
        flag(q, args, "ignoreCase"@, false),
        flag(q, args, "includeEverythingOnAsterisk"@, false),
    ) {
        (Some(p), Some(ignore), Some(everything)) => {
            let case = ignoring(q, ignore);
            let of = match argument(args, "field"@) {
                Some(arg) => items_of(arg),
                None => Seq::empty(),
            };
            if everything && p.len() > 0 && all_stars(p) {
                Some(true)
            } else if of.len() == 0 {
                Some(free_text(q, p, case, at))
            } else if fields(q, of) {
                Some(
                    exists|i: int|
                        0 <= i < of.len() && text_matches(
                            field(q, field_named(q, #[trigger] of[i])->0),
                            p,
                            case,
                        ),
                )
            } else {
                None
            }
        },
        _ => None,
    }
}

/// `cidr()` "filters events based on IPv4 or IPv6 subnet ranges"
/// (functions-cidr). A list from a file is said by no definition here, and the
/// deprecated `negate` by no page clearly.
pub open spec fn cidr_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    if argument(args, "column"@) is Some || argument(args, "file"@) is Some || flag(
        q,
        args,
        "negate"@,
        false,
    ) != Some(false) {
        None
    } else {
        match (field_of(q, args, "field"@), argument(args, "subnet"@)) {
            (Some(name), Some(subnets)) => {
                let of = items_of(subnets);
                if literals(q, of) {
                    Some(
                        exists|i: int|
                            0 <= i < of.len() && in_network(
                                field(q, name),
                                Value::Str(literal(q, #[trigger] of[i])->0),
                            ) is True,
                    )
                } else {
                    None
                }
            },
            _ => None,
        }
    }
}

/// The two texts of `text:contains()` and the like, as they stand to each other:
/// both are expressions. A side without a value has no text.
pub open spec fn text_said(q: Asked, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> Option<bool>
    decreases room(depth), 1nat, 0nat,
{
    if depth >= DEPTH {
        None
    } else {
        match (argument(args, "string"@), argument(args, "substring"@)) {
            (Some(a), Some(b)) => {
                let s = as_text(expr_arg(q, a, depth + 1));
                let w = as_text(expr_arg(q, b, depth + 1));
                Some(
                    s is Some && w is Some && if name == "text:contains"@ {
                        contains(s->0, w->0)
                    } else if name == "text:startsWith"@ {
                        starts(s->0, w->0)
                    } else {
                        ends(s->0, w->0)
                    },
                )
            },
            _ => None,
        }
    }
}

/// `regex()` as a condition (functions-regex): on `@rawstring` and with the flag
/// `m` when it says neither; with `strict=false` "events not matching … are not
/// filtered out". No page says what `!` makes of that.
pub open spec fn regex_said(q: Asked, args: Seq<(Text, Arg)>, negated: bool) -> Option<bool> {
    let name = if argument(args, "field"@) is Some {
        field_of(q, args, "field"@)
    } else {
        Some("@rawstring"@)
    };
    let flags = if argument(args, "flags"@) is Some {
        literal_of(q, args, "flags"@)
    } else {
        Some("m"@)
    };
    match (literal_of(q, args, "regex"@), name, flags, flag(q, args, "strict"@, true)) {
        (Some(pattern), Some(name), Some(flags), Some(strict)) => if !known_flags(flags) || (!strict
            && negated) {
            None
        } else {
            Some(!strict || found(q, field(q, name), pattern, flags))
        },
        _ => None,
    }
}

/// `array:contains()`: an element equals "the exact value" (functions-array-contains).
pub open spec fn contains_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    match (array_name(q, args), literal_of(q, args, "value"@)) {
        (Some(array), Some(of)) => Some(
            exists|i: int|
                (#[trigger] element(q, array, i)) matches Some(v) && as_text(v) == Some(of),
        ),
        _ => None,
    }
}

/// `array:regex()`: "the given pattern matches any of the values of the array"
/// (functions-array-regex). It has no flag when it says none.
pub open spec fn array_regex_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    let flags = if argument(args, "flags"@) is Some {
        literal_of(q, args, "flags"@)
    } else {
        Some(Seq::empty())
    };
    match (array_name(q, args), literal_of(q, args, "regex"@), flags) {
        (Some(array), Some(pattern), Some(flags)) => if known_flags(flags) {
            Some(
                exists|i: int|
                    (#[trigger] element(q, array, i)) matches Some(v) && found(
                        q,
                        v,
                        pattern,
                        flags,
                    ),
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `array:exists()`: "at least one element" passes the condition, "a
/// non-aggregate pipeline", by the name `var` (functions-array-exists). The page
/// names it after the array without `var`; the profile has a box there
/// ("without `var` a box"), and so has this.
pub open spec fn exists_said(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<bool>
    decreases room(depth), 1nat, 0nat,
{
    if depth >= DEPTH {
        None
    } else {
        match (array_name(q, args), literal_of(q, args, "var"@), argument(args, "condition"@)) {
            (Some(array), Some(var), Some(condition)) => Some(
                exists|i: int|
                    (#[trigger] element(q, array, i)) matches Some(v) && passes_condition(
                        bound(q, var, v),
                        condition,
                        depth + 1,
                    ),
            ),
            _ => None,
        }
    }
}

/// Whether the condition of a list function holds: a pipeline of filters, or an
/// expression.
pub open spec fn passes_condition(q: Asked, condition: Arg, depth: nat) -> bool
    decreases room(depth), 9nat, 0nat,
{
    match condition.is {
        Given::Expr(x) => match x.is {
            Kind::Subquery(Some(of)) => pipeline_holds(q, of, depth),
            _ => truth(q, x, depth),
        },
        _ => arg_truth(q, condition, depth),
    }
}

/// Whether the row passes every stage of a pipeline of filters.
pub open spec fn pipeline_holds(q: Asked, pipeline: Pipeline, depth: nat) -> bool
    decreases room(depth), 8nat, 0nat,
{
    forall|i: int|
        0 <= i < pipeline.steps@.len() ==> step_holds(q, #[trigger] pipeline.steps@[i], depth)
}

/// Whether it passes one. `field =~ f()` is "the field as the argument of the
/// function" (`operators.toml`). A stage that is no filter is a box here.
pub open spec fn step_holds(q: Asked, step: Step, depth: nat) -> bool
    decreases room(depth), 7nat, 0nat,
{
    match step.is {
        Stage::Filter(of) => holds(q, of, depth),
        Stage::Call(call) => filtered(
            q,
            call.name@,
            args_of(call),
            call.stray,
            call.negated,
            call.at,
            depth,
        ),
        Stage::Not(call) => filtered(
            q,
            call.name@,
            args_of(call),
            call.stray,
            true,
            call.at,
            depth,
        ),
        Stage::Into(into, Called::Plain(call)) => filtered(
            q,
            call.name@,
            args_of(call).push(("field"@, into)),
            call.stray,
            call.negated,
            call.at,
            depth,
        ),
        Stage::Into(into, Called::Not(_, call)) => filtered(
            q,
            call.name@,
            args_of(call).push(("field"@, into)),
            call.stray,
            true,
            call.at,
            depth,
        ),
        _ => unsaid(q, "stage"@, step.at),
    }
}

/// What a filter's function says of the row, without any `!`; none for a form
/// that no page gives a meaning.
pub open spec fn said(
    q: Asked,
    name: Text,
    args: Seq<(Text, Arg)>,
    negated: bool,
    at: ByteSpan,
    depth: nat,
) -> Option<bool>
    decreases room(depth), 1nat, 1nat,
{
    if depth >= DEPTH {
        None
    } else if name == "test"@ {
        match argument(args, "expression"@) {
            Some(arg) => Some(arg_truth(q, arg, depth + 1)),
            None => None,
        }
    } else if name == "in"@ {
        in_said(q, args)
    } else if name == "wildcard"@ {
        wildcard_said(q, args, at)
    } else if name == "cidr"@ {
        cidr_said(q, args)
    } else if name == "text:contains"@ || name == "text:startsWith"@ || name == "text:endsWith"@ {
        text_said(q, name, args, depth)
    } else if name == "regex"@ {
        regex_said(q, args, negated)
    } else if name == "array:contains"@ {
        contains_said(q, args)
    } else if name == "array:regex"@ {
        array_regex_said(q, args)
    } else if name == "array:exists"@ {
        exists_said(q, args, depth)
    } else {
        None
    }
}

/// A call that is a box is "asked by its name and the values of its arguments".
pub open spec fn boxed_call(q: Asked, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> bool
    decreases room(depth), 1nat, 0nat,
{
    says_so(
        q.env,
        name,
        if depth >= DEPTH {
            Seq::empty()
        } else {
            Seq::new(
                args.len(),
                |i: int|
                    if 0 <= i < args.len() {
                        arg_value(q, args[i].1, depth + 1)
                    } else {
                        Value::Missing
                    },
            )
        },
    )
}

/// Whether a call of a filter keeps the row: `!` turns it, "the inverse of the
/// result" (functions-test, "Negatable Function Operation"). `stray` says that
/// an argument fits no parameter.
pub open spec fn filtered(
    q: Asked,
    name: Text,
    args: Seq<(Text, Arg)>,
    stray: bool,
    negated: bool,
    at: ByteSpan,
    depth: nat,
) -> bool
    decreases room(depth), 2nat, 0nat,
{
    if depth >= DEPTH {
        unsaid(q, "deep"@, at) != negated
    } else {
        let of = if !stray && binds(name, args) {
            said(q, name, args, negated, at, depth)
        } else {
            None
        };
        match of {
            Some(b) => b != negated,
            None => boxed_call(q, name, args, depth) != negated,
        }
    }
}

// ---- Facts from the cases
// Small things that `tests/cases/cql.json` shows of rows, proved of the
// definitions above.
/// A row without columns, of which nothing is made, has no `x`.
proof fn fact_an_event_without_the_field(q: Asked)
    requires
        q.row == Seq::<(Text, Value)>::empty(),
        q.cols.made == Set::<Text>::empty(),
        q.cols.lists == Set::<Text>::empty(),
        q.cols.elements == Map::<Text, Text>::empty(),
    ensures
        field(q, "x"@) == Value::Missing,
{
    reveal_strlit("x");
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@id");
    reveal_with_fuel(last_open, 2);
    reveal_with_fuel(column, 2);
    reveal_with_fuel(opentide_semantics::value::below, 2);
    assert(column_of("x"@) =~= "x"@);
}

/// No pattern equals a field that is not there.
proof fn fact_nothing_equals_a_missing_value(q: Asked, p: Text)
    ensures
        !equals(q, Value::Missing, p),
{
}

/// "not equals keeps events without the field", "not before a filter keeps
/// events without the field": `x!=abc` and `not x=abc`.
proof fn fact_not_equals_holds_without_the_field(
    q: Asked,
    at: ByteSpan,
    unequal: Compared,
    equal: Compared,
    inner: Box<Filter>,
)
    requires
        unequal.field matches Some(name) && name@ == "x"@,
        unequal.sign is Ne,
        unequal.value matches Operand::Text(p) && p@ == "abc"@,
        equal.field == unequal.field,
        equal.sign is Eq,
        equal.value == unequal.value,
        (*inner).is == Asks::Field(equal),
        field(q, "x"@) == Value::Missing,
    ensures
        holds(q, Filter { at, is: Asks::Field(unequal) }, 0),
        holds(q, Filter { at, is: Asks::Not(inner) }, 0),
        !holds(q, Filter { at, is: Asks::Field(equal) }, 0),
{
    reveal_with_fuel(holds, 2);
}

/// "a star alone asks that the field is there": `x=*` does not hold without
/// `x`, and holds for an empty one.
proof fn fact_a_star_asks_for_the_field(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Text(p) && p@ == "*"@,
    ensures
        field(q, "x"@) == Value::Missing ==> !holds(q, Filter { at, is: Asks::Field(of) }, 0),
        field(q, "x"@) == Value::Str(Seq::empty()) ==> holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
{
    reveal_strlit("*");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
}

/// "a parameter without a value is a star": `x=?p`.
proof fn fact_a_parameter_without_a_default_asks_for_the_field(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Parameter(p) && p.default is None,
    ensures
        holds(q, Filter { at, is: Asks::Field(of) }, 0) == there(field(q, "x"@)),
{
    reveal_strlit("*");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
}

/// A pattern without a `*` matches itself.
proof fn fact_a_text_matches_itself(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '*',
    ensures
        glob(s, pieces(s, Case::Exact)),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = pieces(s, Case::Exact);
        fact_a_text_matches_itself(s.skip(1));
        assert(p.skip(1) =~= pieces(s.skip(1), Case::Exact));
        assert(p[0] == Piece::Is(seq![s[0]]));
        assert(s.take(1) =~= seq![s[0]]);
    }
}

/// "equals is exact and case-sensitive": `x=abc` holds for `abc` and not for
/// `ABC`.
proof fn fact_equals_is_exact(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Text(p) && p@ == "abc"@,
    ensures
        field(q, "x"@) == Value::Str("abc"@) ==> holds(q, Filter { at, is: Asks::Field(of) }, 0),
        field(q, "x"@) == Value::Str("ABC"@) ==> !holds(q, Filter { at, is: Asks::Field(of) }, 0),
{
    reveal_strlit("abc");
    reveal_strlit("ABC");
    reveal_with_fuel(holds, 1);
    fact_a_text_matches_itself("abc"@);
    assert(!all_stars("abc"@)) by {
        assert("abc"@[0] != '*');
    }
    assert("abc"@.skip(0) =~= "abc"@);
    assert(!writes_number("abc"@));
    assert(pieces("abc"@, Case::Exact)[0] == Piece::Is(seq!['a']));
    assert("ABC"@.take(1)[0] == 'A');
    assert(!starts("ABC"@, seq!['a']));
}

/// The last `*` of a pattern takes any rest.
proof fn fact_a_last_star_takes_the_rest(s: Text)
    ensures
        glob(s, seq![Piece::Run]),
    decreases s.len(),
{
    let end = seq![Piece::Run];
    assert(end.skip(1) =~= Seq::<Piece>::empty());
    if s.len() > 0 {
        fact_a_last_star_takes_the_rest(s.skip(1));
    } else {
        assert(glob(s, end.skip(1)));
    }
}

/// `*b*` matches `abc`.
proof fn fact_a_part_is_found()
    ensures
        glob(seq!['a', 'b', 'c'], seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run]),
{
    let p = seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run];
    assert(p.skip(1).skip(1) =~= seq![Piece::Run]);
    let c = seq!['c'];
    fact_a_last_star_takes_the_rest(c);
    let bc = seq!['b', 'c'];
    assert(bc.take(1) =~= seq!['b']);
    assert(bc.skip(1) =~= c);
    assert(glob(bc, p.skip(1)));
    assert(glob(bc, p));
    let abc = seq!['a', 'b', 'c'];
    assert(abc.skip(1) =~= bc);
}

/// It does not match `ABC`.
proof fn fact_a_part_is_in_its_case()
    ensures
        !glob(seq!['A', 'B', 'C'], seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run]),
{
    let p = seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run];
    let none = Seq::<char>::empty();
    let last = seq!['C'];
    let tail = seq!['B', 'C'];
    let big = seq!['A', 'B', 'C'];
    assert(big.skip(1) =~= tail);
    assert(tail.skip(1) =~= last);
    assert(last.skip(1) =~= none);
    assert(!starts(none, seq!['b']));
    assert(!glob(none, p.skip(1)));
    assert(!glob(none, p));
    assert(!starts(last, seq!['b'])) by {
        assert(last.take(1)[0] == 'C');
    }
    assert(!glob(last, p.skip(1)));
    assert(!glob(last, p));
    assert(!starts(tail, seq!['b'])) by {
        assert(tail.take(1)[0] == 'B');
    }
    assert(!glob(tail, p.skip(1)));
    assert(!glob(tail, p));
    assert(!starts(big, seq!['b'])) by {
        assert(big.take(1)[0] == 'A');
    }
    assert(!glob(big, p.skip(1)));
}

/// "like is a part of the value": `x like b` holds for `abc` and not for `ABC`.
proof fn fact_like_is_a_part(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Like,
        of.value matches Operand::Text(p) && p@ == "b"@,
    ensures
        field(q, "x"@) == Value::Str(seq!['a', 'b', 'c']) ==> holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
        field(q, "x"@) == Value::Str(seq!['A', 'B', 'C']) ==> !holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
{
    reveal_strlit("b");
    reveal_with_fuel(holds, 1);
    assert(pieces(anywhere("b"@), Case::Exact) =~= seq![
        Piece::Run,
        Piece::Is(seq!['b']),
        Piece::Run,
    ]);
    fact_a_part_is_found();
    fact_a_part_is_in_its_case();
}

/// "not less than keeps what is not a number": `x<5` and a text that is no
/// number.
proof fn fact_a_text_is_below_nothing(q: Asked, at: ByteSpan, of: Compared, inner: Box<Filter>)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Lt,
        of.value matches Operand::Text(p) && p@ == "5"@,
        (*inner).is == Asks::Field(of),
        field(q, "x"@) == Value::Str("abc"@),
    ensures
        !holds(q, Filter { at, is: Asks::Field(of) }, 0),
        holds(q, Filter { at, is: Asks::Not(inner) }, 0),
{
    reveal_strlit("abc");
    reveal_with_fuel(holds, 2);
    assert("abc"@.skip(0) =~= "abc"@);
    assert(number(Value::Str("abc"@)) is None);
}

/// "or binds closer than and": the tree of `a and not b or c` is `a and
/// ((not b) or c)`, and each part is one or more deeper.
proof fn fact_and_not_or(
    q: Asked,
    and: Filter,
    or: Filter,
    not: Filter,
    a: Filter,
    b: Box<Filter>,
    c: Filter,
)
    requires
        and.is matches Asks::And(of) && of@ == seq![a, or],
        or.is matches Asks::Or(of) && of@ == seq![not, c],
        not.is == Asks::Not(b),
    ensures
        holds(q, and, 0) == (holds(q, a, 1) && (!holds(q, *b, 4) || holds(q, c, 2))),
{
    reveal_with_fuel(holds, 4);
    let outer = seq![a, or];
    let inner = seq![not, c];
    assert(outer[0] == a && outer[1] == or);
    assert(inner[0] == not && inner[1] == c);
    assert(holds(q, not, 2) == !holds(q, *b, 4));
    assert(holds(q, or, 1) == (holds(q, not, 2) || holds(q, c, 2)));
}

/// `!(a == 1)` with `a` missing: the condition holds, its value is none.
proof fn fact_not_of_a_comparison_with_a_missing_field(
    q: Asked,
    not: Expr,
    paren: Expr,
    arg: Box<Arg>,
    compare: Expr,
    a: Expr,
    one_: Expr,
)
    requires
        not.is matches Kind::Not(of) && *of == paren,
        paren.is == Kind::Paren(arg),
        (*arg).is == Given::Expr(compare),
        compare.is matches Kind::Binary(parts, ops) && parts@ == seq![a, one_] && ops@ == seq![
            Operator::Eq,
        ],
        a.is matches Kind::Name(name) && name@ == "a"@,
        one_.is matches Kind::Number(n) && n@ == "1"@,
        field(q, "a"@) == Value::Missing,
    ensures
        truth(q, not, 1),
        value(q, not, 1) == Value::Missing,
{
    reveal_strlit("a");
    reveal_strlit("true");
    reveal_strlit("false");
    reveal_with_fuel(value, 4);
    reveal_with_fuel(truth, 4);
    reveal_with_fuel(folded, 2);
    reveal_with_fuel(arg_value, 2);
    reveal_with_fuel(kind, 3);
    assert(!"a"@.contains('*'));
    let ops = seq![Operator::Eq];
    assert(!ops.contains(Operator::Link));
    assert(ops.last() == Operator::Eq);
    assert(value(q, a, 5) == Value::Missing);
    assert(value(q, compare, 4) == Value::Missing);
    assert(value(q, paren, 3) == Value::Missing);
}

/// "not in keeps events without the field": `!in(x, values=[abc])`.
proof fn fact_not_in_holds_without_the_field(
    q: Asked,
    at: ByteSpan,
    name: Expr,
    values: Expr,
    listed_: Vec<Arg>,
)
    requires
        name.is matches Kind::Name(x) && x@ == "x"@,
        values.is == Kind::Array(listed_),
        listed_@.len() == 1,
        literal(q, listed_@[0]) is Some,
        field(q, "x"@) == Value::Missing,
    ensures
        filtered(
            q,
            "in"@,
            seq![
                ("field"@, Arg { at, is: Given::Expr(name) }),
                ("values"@, Arg { at, is: Given::Expr(values) }),
            ],
            false,
            true,
            at,
            0,
        ),
{
    reveal_strlit("x");
    reveal_strlit("in");
    reveal_strlit("test");
    reveal_strlit("field");
    reveal_strlit("values");
    reveal_strlit("ignoreCase");
    reveal_strlit("wildcard");
    reveal_with_fuel(argument, 3);
    let field_arg = Arg { at, is: Given::Expr(name) };
    let values_arg = Arg { at, is: Given::Expr(values) };
    let args = seq![("field"@, field_arg), ("values"@, values_arg)];
    assert(args.skip(1) =~= seq![("values"@, values_arg)]);
    assert(args.skip(1).skip(1) =~= Seq::<(Text, Arg)>::empty());
    assert(is_parameter("in"@, "field"@));
    assert(is_parameter("in"@, "values"@));
    assert(binds("in"@, args));
    assert(argument(args, "ignoreCase"@) is None);
    assert(unticked("x"@) == "x"@);
    assert(literals(q, listed_@));
    assert("in"@ != "test"@);
    assert(in_said(q, args) == Some(false));
}

/// "free text": `*` holds for an event without any field, a word does not.
proof fn fact_free_text_of_an_empty_event(q: Asked, at: ByteSpan, star: Operand, word: Operand)
    requires
        star matches Operand::Text(p) && p@ == "*"@,
        word matches Operand::Text(p) && p@ == "evil"@,
        q.row == Seq::<(Text, Value)>::empty(),
        q.cols.event is Row,
    ensures
        holds(q, Filter { at, is: Asks::Free(star) }, 0),
        !holds(q, Filter { at, is: Asks::Free(word) }, 0),
{
    reveal_strlit("*");
    reveal_strlit("evil");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
    assert(!all_stars("evil"@)) by {
        assert("evil"@[0] != '*');
    }
    let kept = Seq::<(Text, Value)>::empty().filter(|c: (Text, Value)| !own(c.0));
    reveal(Seq::filter);
    assert(kept =~= Seq::<(Text, Value)>::empty());
    assert(leaves(Value::Map(kept)) =~= Seq::<Value>::empty()) by {
        assert(opentide_semantics::value::leaves_under(kept) =~= Seq::<Seq<Value>>::empty());
        reveal_with_fuel(Seq::flatten, 1);
    }
}

/// "array:contains looks at each element up to the first gap".
proof fn fact_an_array_ends_at_its_first_gap(q: Asked)
    requires
        !q.cols.lists.contains(column_of("x"@)),
        field(q, element_field("x"@, 1)) == Value::Missing,
    ensures
        element(q, "x"@, 2) is None,
{
}

/// Past our limit a filter is a box.
proof fn fact_too_deep_is_a_box(q: Asked, filter: Filter)
    ensures
        holds(q, filter, DEPTH as nat) == unsaid(q, "deep"@, filter.at),
{
}

} // verus!
