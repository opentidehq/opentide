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
//! The functions that are not filters (`lower`, `format`, `replace`, …) are in
//! the modules below: `values` says what [`values::call_value`] of one is, and
//! [`values::call_kind`] what is known of it beforehand.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::cql::seen::parameter_said;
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
use opentide_semantics::function::{get, present};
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

#[cfg(verus_keep_ghost)]
use self::values::{arg_values, call_kind, call_value, vendors_value};

pub mod captures;
mod facts;
pub mod format;
pub mod numbers;
pub mod texts;
pub mod times;
pub mod values;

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
    /// The columns that hold a list ([`list_column`]): the elements of an array of
    /// LogScale's, whose fields are `a[0]`, `a[1]`.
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

/// The most parts that a chain of operators may have. A limit of ours too.
pub const CHAIN: u64 = 16;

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

/// What a box of a form is told of the event beside its row, which leaves out the
/// module's own columns. LogScale may answer two events apart that differ only in
/// their time, in when they arrived or in their id, so a box is told these. A free
/// search reads the event as it was sent, so a box is told that too where a column
/// keeps it. A dropped `@timestamp` takes the time away, and rows that are no longer
/// the events have no arrival and no id.
pub open spec fn event_args(q: Asked) -> Seq<Value> {
    (if q.cols.no_time {
        Seq::empty()
    } else {
        seq![read(q, "$time"@)]
    }) + (if q.cols.changed {
        Seq::empty()
    } else {
        seq![read(q, "$arrived"@), read(q, "$id"@)]
    }) + (if q.cols.event is Kept {
        seq![read(q, "$event"@)]
    } else {
        Seq::empty()
    })
}

/// What a box of a form is told: the row, the text of the form, the rest of the
/// event, and the elements that are looked at.
#[verifier::opaque]
pub open spec fn form_args(q: Asked, at: ByteSpan) -> Seq<Value> {
    seq![Value::Map(visible(q.row)), Value::Str(source_at(q.query, at))] + event_args(q)
        + q.cols.around.map_values(|name: Text| field(q, name))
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

/// The column a module has for the elements of an array that is one column. It has a
/// name of its own, since an array and a field of its name are two: "splitString(by=\"\n\",
/// as=@rawstring) | split(@rawstring)" (functions-splitstring).
pub open spec fn list_column(array: Text) -> Text {
    column_of(array) + seq!['[', ']']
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

/// The list that a name such as `a[2]` is in: `a`, where that column is one. A name
/// that only begins like one, as `a[0].x`, is a field of its own.
pub open spec fn list_of(q: Asked, name: Text) -> Option<Text> {
    let at = last_open(name);
    if 0 <= at && name.last() == ']' && q.cols.lists.contains(list_column(name.take(at)))
        && numbered(name) {
        Some(name.take(at))
    } else {
        None
    }
}

/// Whether a name ends in `[`, a number and `]` as an element's is written: digits
/// without a leading zero. `a[01]`, `a[x]` and `a[]` are the name of no element.
pub open spec fn numbered(name: Text) -> bool {
    let at = last_open(name);
    let digits = name.subrange(at + 1, name.len() - 1);
    0 <= at < name.len() - 1 && name.last() == ']' && digits.len() > 0 && (digits.len() == 1
        || digits[0] != '0') && (forall|i: int|
        0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9')
}

/// The number between the last `[` and the `]` that ends a name, written without a
/// leading zero: `a[01]` is not `a[1]`. No list is that long
/// that a number above `i64::MAX` would be in it.
pub open spec fn index_of(name: Text) -> Option<nat> {
    let at = last_open(name);
    let digits = name.subrange(at + 1, name.len() - 1);
    if 0 <= at < name.len() - 1 && name.last() == ']' && digits.len() > 0 && (digits.len() == 1
        || digits[0] != '0') && (forall|i: int|
        0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9') && digits_value(digits)
        <= i64::MAX {
        Some(digits_value(digits))
    } else {
        None
    }
}

/// An element of a list column.
pub open spec fn item(q: Asked, list: Text, at: nat) -> Value {
    one(get(column(Value::Map(q.row), list_column(list)), Value::Int(at as int)))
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

/// The dialect a pattern is read in: Java's. LogScale's engine "closely follows
/// re2j … very close to Java's" (functions-replace), and no dialect of a
/// module's is closer to what the pages say.
pub open spec fn dialect() -> Dialect {
    Dialect::Java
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

/// Whether a regular expression begins with `(?i)`, which is the flag `i`.
pub open spec fn starts_insensitive(p: Text) -> bool {
    p.len() >= 4 && p[0] == '(' && p[1] == '?' && p[2] == 'i' && p[3] == ')'
}

/// The flags of a regular expression, with the `i` that it begins with.
///
/// LogScale's engine V2, the default since 1.236, applies a `(?i)` at the start to
/// a whole alternation, as this does; V1 applied it to the first branch only
/// (https://library.humio.com/crowdstrike-query-language/syntax-regex-engines.html).
pub open spec fn all_flags(p: Text, flags: Text) -> Text {
    if starts_insensitive(p) {
        flags.push('i')
    } else {
        flags
    }
}

/// Where the first `>` stands, from a place on.
pub open spec fn closing(s: Text, from: nat) -> Option<nat>
    decreases s.len() - from,
{
    if from >= s.len() {
        None
    } else if s[from as int] == '>' {
        Some(from)
    } else {
        closing(s, from + 1)
    }
}

/// Whether what follows a `(` names the group as `(?P<name>`, which LogScale
/// "does not support"
/// (https://library.humio.com/crowdstrike-query-language/syntax-regex-diffs.html).
pub open spec fn python_name(r: Text) -> bool {
    r.len() >= 3 && r[0] == '?' && r[1] == 'P' && r[2] == '<'
}

/// How many characters after a `(` give the group a name: `?<name>`, and no look
/// behind (`?<=`, `?<!`).
pub open spec fn name_length(r: Text) -> Option<nat> {
    if !(r.len() >= 2 && r[0] == '?' && r[1] == '<') || (r.len() > 2 && (r[2] == '=' || r[2]
        == '!')) {
        None
    } else {
        match closing(r, 2) {
            Some(at) => Some(at + 1),
            None => None,
        }
    }
}

/// A text before what may be none.
pub open spec fn behind(head: Text, rest: Option<Text>) -> Option<Text> {
    match rest {
        Some(rest) => Some(head + rest),
        None => None,
    }
}

/// Where a quotation ends: behind the first `\E` from a place on, and at the end
/// of the text where there is none. Java: "`\Q` Nothing, but quotes all characters
/// until `\E`" (java.util.regex.Pattern, "Quotation").
pub open spec fn quote_ends(s: Text, from: nat) -> nat
    decreases s.len() - from,
{
    if from + 1 >= s.len() {
        s.len()
    } else if s[from as int] == '\\' && s[(from + 1) as int] == 'E' {
        from + 2
    } else {
        quote_ends(s, from + 1)
    }
}

/// A regular expression with its named groups as plain ones, read in so many
/// classes. None for one that refers back to a group by its name (`\k`), which
/// plain groups cannot say, and for one that names a group as `(?P<name>`, which
/// LogScale does not read. A character after a `\` is itself, and a `(` in a
/// class is no group. What a `\Q` quotes is taken as it is, also in a class: it
/// opens no group, begins and ends no class and refers to nothing.
pub open spec fn plain_groups(s: Text, classes: nat) -> Option<Text>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s[0] == '\\' {
        if s.len() == 1 {
            Some(s)
        } else if s[1] == 'k' && classes == 0 {
            None
        } else if s[1] == 'Q' {
            let end = quote_ends(s, 2);
            if 2 <= end <= s.len() {
                behind(s.take(end as int), plain_groups(s.skip(end as int), classes))
            } else {
                None
            }
        } else {
            behind(s.take(2), plain_groups(s.skip(2), classes))
        }
    } else {
        let rest = s.skip(1);
        let inside: nat = if s[0] == '[' {
            classes + 1
        } else if s[0] == ']' && classes > 0 {
            (classes - 1) as nat
        } else {
            classes
        };
        let name: nat = if s[0] == '(' && classes == 0 {
            match name_length(rest) {
                Some(n) => n,
                None => 0,
            }
        } else {
            0
        };
        let left = if name <= rest.len() {
            rest.skip(name as int)
        } else {
            rest
        };
        if s[0] == '(' && classes == 0 && python_name(rest) {
            None
        } else {
            behind(seq![s[0]], plain_groups(left, inside))
        }
    }
}

/// How many characters a pattern may have: with more, its groups have no number in a
/// module. A limit of ours, not LogScale's.
pub const LONGEST: u32 = u32::MAX;

/// The pattern that is searched for: without a `(?i)` at its start, its named
/// groups plain ones.
pub open spec fn read_pattern(p: Text) -> Option<Text> {
    if p.len() > LONGEST {
        None
    } else {
        plain_groups(
            if starts_insensitive(p) {
                p.skip(4)
            } else {
                p
            },
            0,
        )
    }
}

/// Whether a regular expression has a match anywhere in the text of a value:
/// "Regular expressions are not anchored by default" (syntax-operators). One whose
/// pattern a module's dialect does not read finds nothing here; it is a box when
/// the module is finished (`unread.rs`).
pub open spec fn found(q: Asked, v: Value, pattern: Text, flags: Text) -> bool {
    as_text(v) matches Some(s) && (read_pattern(pattern) matches Some(plain) && (regex_matches(
        dialect(),
        plain,
        module_flags(flags),
        regex_case(q, all_flags(pattern, flags)),
        Matches::Part,
        s,
    ) matches Some(of) && of.len() > 0))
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
        parameter_said(q.env, p.name@)
    }
}

// ---- Comparisons
/// The number that a comparison reads a value as, its [`number`]. A boolean is none:
/// a field that an event sends as `true` holds the text `true`, since "values are
/// basically strings" (syntax-expressions).
#[verifier::opaque]
pub open spec fn counted(v: Value) -> Option<Value> {
    number(v)
}

/// Whether two values are numbers, and the same one.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    counted(a) matches Some(x) && (counted(b) matches Some(y) && key(x) == key(y))
}

/// Whether two values have the same text.
pub open spec fn same_text(a: Value, b: Value) -> bool {
    as_text(a) matches Some(x) && (as_text(b) matches Some(y) && x == y)
}

/// The order of two values: "`<`, `<=`, `>`, `>=` … read numbers; a value that
/// is none gives no result" (profile, "conversion").
pub open spec fn ordered(sign: Sign, a: Value, b: Value) -> Value {
    match (counted(a), counted(b)) {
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
///
/// Where `numeric`, the module knows that the value is a number, and it is compared
/// as one: how LogScale writes a number that it counted itself is on no page, and
/// as numbers the two are the same however they are written. That is our choice
/// where the pages are silent.
pub open spec fn equals(q: Asked, v: Value, p: Text, numeric: bool) -> bool {
    if p.len() > 0 && all_stars(p) {
        there(v)
    } else if writes_number(p) && (numeric || other(q, "number_equality"@)) {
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
        Sign::Eq => equals(q, v, p, is_number(q, name)),
        Sign::Ne => !equals(q, v, p, is_number(q, name)),
        Sign::Like => text_matches(v, anywhere(p), Case::Exact),
        _ => ordered(sign, v, Value::Str(p)) == Value::Bool(true),
    }
}

/// `field = /regex/`: "the only specified field" (syntax-filters).
pub open spec fn regex_filter(q: Asked, name: Text, sign: Sign, r: Regex, at: ByteSpan) -> bool {
    if !known_flags(r.flags@) || read_pattern(r.pattern@) is None {
        unsaid(q, "regex"@, at)
    } else {
        match sign {
            Sign::Eq => found(q, field(q, name), r.pattern@, r.flags@),
            Sign::Ne => !found(q, field(q, name), r.pattern@, r.flags@),
            _ => unsaid(q, "regex"@, at),
        }
    }
}

/// `field = value`.
pub open spec fn compared(q: Asked, of: Compared, at: ByteSpan) -> bool {
    match of.field {
        // A regular expression or a parameter in the place of a field: the
        // grammar has a name there.
        None => unsaid(q, "filter"@, at),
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

/// What the event is read as where it is still there, and of the
/// row itself where it is not: every value of the row, or
/// what the column that keeps them holds.
pub open spec fn event_value(q: Asked) -> Value {
    if q.cols.event is Kept {
        read(q, "$event"@)
    } else {
        Value::List(leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)))))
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
        None => unsaid(q, "free text"@, at),
    }
}

/// A search that names no field.
pub open spec fn free(q: Asked, of: Operand, at: ByteSpan) -> bool {
    match of {
        Operand::Text(p) => free_text(q, p@, Case::Exact, at),
        Operand::Parameter(p) => free_text(q, parameter_text(q, p), Case::Exact, at),
        // "A free regex looks in any field".
        Operand::Regex(r) => if !known_flags(r.flags@) || read_pattern(r.pattern@) is None {
            unsaid(q, "regex"@, at)
        } else {
            match sent(q) {
                Some(values) => some_found(q, values, r),
                None => unsaid(q, "free text"@, at),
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
        unsaid(q, "filter"@, filter.at)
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
            Asks::Deep => unsaid(q, "filter"@, filter.at),
            Asks::Broken => unsaid(q, "filter"@, filter.at),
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

/// Whether an operator calculates.
pub open spec fn calculates(op: Operator) -> bool {
    gives(op) is Num
}

/// Whether the operators of a chain are said here: one that compares, or as many that
/// calculate as we follow. No page says what `a < b < c` is, nor an operator that compares
/// beside one that calculates without parentheses, and `<=>` is no operator on values.
pub open spec fn chained(parts: Seq<Expr>, ops: Seq<Operator>) -> bool {
    &&& parts.len() == ops.len() + 1
    &&& 1 <= ops.len() < CHAIN
    &&& ops.len() == 1 && !(ops[0] is Link) || forall|i: int|
        0 <= i < ops.len() ==> calculates(#[trigger] ops[i])
}

/// What is statically known of an expression. Of one that is a box, for it stands too deep
/// or is not said here, nothing is.
pub open spec fn kind(q: Asked, expr: Expr, depth: nat) -> Ty
    decreases expr, 1nat,
{
    if depth >= DEPTH {
        Ty::Any
    } else {
        kind_of(q, expr, depth)
    }
}

/// The same above our limit.
pub open spec fn kind_of(q: Asked, expr: Expr, depth: nat) -> Ty
    decreases expr, 0nat,
{
    match expr.is {
        Kind::Text(_) => Ty::Str,
        // One beyond the greatest double is no number, and so its text ([`written_number`]).
        Kind::Number(raw) => if read_number(raw@) is Some {
            Ty::Num
        } else {
            Ty::Any
        },
        Kind::Signed(raw) => if read_number(raw@) is Some {
            Ty::Num
        } else {
            Ty::Any
        },
        Kind::Minus(_) => Ty::Num,
        Kind::Bool(..) | Kind::Not(_) => Ty::Bool,
        Kind::Name(name) => if !name@.contains('*') && is_number(q, name@) {
            Ty::Num
        } else {
            Ty::Any
        },
        Kind::Paren(of) => match of.is {
            Given::Expr(x) => kind(q, x, depth + 1),
            _ => Ty::Any,
        },
        Kind::Binary(parts, ops) => if chained(parts@, ops@) {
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

/// Whether an expression is known to give a number by what it is written with. What a call
/// gives may be the vendor's, and so any value.
pub open spec fn counts(q: Asked, expr: Expr, depth: nat) -> bool {
    kind(q, expr, depth) is Num && !of_a_call(expr)
}

/// Whether an expression is a call, also between parentheses.
pub open spec fn of_a_call(expr: Expr) -> bool
    decreases expr,
{
    match expr.is {
        Kind::Call(_) => true,
        Kind::Paren(of) => match of.is {
            Given::Expr(x) => of_a_call(x),
            _ => false,
        },
        _ => false,
    }
}

/// The number that a calculation reads of a part: one that is known to be a number as it
/// is, and any other value as the double it reads as, a boolean as no number.
pub open spec fn measured(q: Asked, expr: Expr, depth: nat) -> Value
    decreases room(depth), 6nat, 0nat,
{
    if counts(q, expr, depth) {
        numeric(q, expr, depth)
    } else {
        numbers::double(numeric(q, expr, depth))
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
        unsaid_value(q, "expression"@, expr.at)
    } else {
        match expr.is {
            Kind::Text(s) => Value::Str(s@),
            Kind::Number(s) => written_number(s@),
            Kind::Signed(s) => written_number(s@),
            Kind::Bool(b, _) => Value::Bool(b),
            // A pattern in the place of a field names no one field.
            Kind::Name(name) => if name@.contains('*') {
                unsaid_value(q, "expression"@, expr.at)
            } else {
                field(q, name@)
            },
            Kind::Paren(of) => match of.is {
                Given::Expr(x) => value(q, x, depth + 1),
                _ => unsaid_value(q, "expression"@, expr.at),
            },
            Kind::Minus(of) => arithmetic(
                Operation::Subtract,
                Value::Int(0),
                measured(q, *of, depth + 1),
            ),
            // A `!` counts twice towards our limit, as `not` does.
            Kind::Not(of) => negation(value(q, *of, depth + 2)),
            Kind::Binary(parts, ops) => if chained(parts@, ops@) {
                folded(q, parts@, ops@, ops@.len(), depth)
            } else {
                unsaid_value(q, "expression"@, expr.at)
            },
            // "Filter functions … evaluate to … true or false"
            // (syntax-expressions).
            Kind::Call(call) => if is_filter(call.name@) {
                Value::Bool(expression_holds(q, call, depth))
            } else if argument(args_of(call), "as"@) is Some {
                // `as` names the column that a stage writes, and an expression writes none:
                // the call has an argument too many.
                vendors_value(q, call.name@, args_of(call), call.at, depth)
            } else {
                call_value(q, call, depth)
            },
            Kind::Parameter(p) => Value::Str(parameter_text(q, p)),
            Kind::Array(_) | Kind::Subquery(_) | Kind::Named(..) => unsaid_value(
                q,
                "expression"@,
                expr.at,
            ),
            Kind::Deep => unsaid_value(q, "expression"@, expr.at),
            Kind::Broken => unsaid_value(q, "expression"@, expr.at),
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
        } else if calculates(op) {
            measured(q, parts[0], depth + 1)
        } else if reads_numbers(op) {
            numeric(q, parts[0], depth + 1)
        } else {
            value(q, parts[0], depth + 1)
        };
        let ka = if n > 1 {
            gives(ops[n - 2])
        } else {
            kind(q, parts[0], depth + 1)
        };
        let b = if calculates(op) {
            measured(q, parts[n as int], depth + 1)
        } else if reads_numbers(op) {
            numeric(q, parts[n as int], depth + 1)
        } else {
            value(q, parts[n as int], depth + 1)
        };
        applied(q, op, a, ka, b, kind(q, parts[n as int], depth + 1))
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
        unsaid(q, "expression"@, expr.at)
    } else {
        match expr.is {
            Kind::Paren(of) => match of.is {
                Given::Expr(x) => truth(q, x, depth + 1),
                _ => boolean(value(q, expr, depth)) == Some(true),
            },
            Kind::Not(of) => if kind(q, *of, depth + 2) is Bool {
                !truth(q, *of, depth + 2)
            } else {
                boolean(value(q, expr, depth)) == Some(true)
            },
            _ => boolean(value(q, expr, depth)) == Some(true),
        }
    }
}

// ---- Arguments
/// The arguments of a call, each with the name of its parameter.
pub open spec fn args_of(call: Call) -> Seq<(Text, Arg)> {
    call.args@.map_values(|p: (String, Arg)| (p.0@, p.1))
}

/// Whether a function's parameter takes the name of a field: its type is `field` in the
/// catalogue (`data/catalogs/cql/functions.toml`).
pub uninterp spec fn takes_field(function: Text, parameter: Text) -> bool;

/// The field that an argument of such a parameter writes, as a name or a text.
pub open spec fn field_written(arg: Arg) -> Option<Text> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Name(s) => Some(s@),
            Kind::Text(s) => Some(s@),
            _ => None,
        },
        Given::Word(_, s) => Some(s@),
        _ => None,
    }
}

/// What a box is told of the items of a `[…]`.
pub open spec fn told_items(q: Asked, names: bool, of: Seq<Arg>, depth: nat) -> Seq<Value>
    decreases room(depth), 7nat, 0nat,
{
    if depth >= DEPTH {
        Seq::empty()
    } else {
        Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    told_value(q, names, of[i], depth + 1)
                } else {
                    Value::Missing
                },
        )
    }
}

/// What a box is told of an argument: the value of the field that it names, where the
/// parameter takes a field's name (`names`), else the argument's own value. Of `[…]` it is
/// the list of what it is told of the items, without those that have no value. The box is
/// told the whole event beside it, so which one has none is no secret to the vendor.
pub open spec fn told_value(q: Asked, names: bool, arg: Arg, depth: nat) -> Value
    decreases room(depth), 8nat, 0nat,
{
    if depth >= DEPTH {
        unsaid_value(q, "expression"@, arg.at)
    } else if names && field_written(arg) is Some {
        field(q, field_written(arg)->0)
    } else {
        match arg.is {
            Given::Expr(x) => match x.is {
                Kind::Array(of) => Value::List(present(told_items(q, names, of@, depth))),
                _ => arg_value(q, arg, depth),
            },
            _ => arg_value(q, arg, depth),
        }
    }
}

/// The value of an argument. A `[…]` is no value of its own: a function takes its items one
/// by one ([`items_of`]).
pub open spec fn arg_value(q: Asked, arg: Arg, depth: nat) -> Value
    decreases room(depth), 6nat, 0nat,
{
    if depth >= DEPTH {
        unsaid_value(q, "expression"@, arg.at)
    } else {
        match arg.is {
            Given::Expr(x) => value(q, x, depth),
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
            unsaid_value(q, "expression"@, arg.at)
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

/// The saved search's parameter `?p` that an argument is.
pub open spec fn parameter_of(arg: Arg) -> Option<Parameter> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Parameter(p) => Some(p),
            _ => None,
        },
        _ => None,
    }
}

/// Whether an argument has one text, whatever the vendor gives a parameter. One with a
/// default stands for its default or for `*`, and which is open ([`parameter_text`]): a
/// pattern or a subnet that may be either is no one pattern, and its call is the vendor's.
pub open spec fn settled(arg: Arg) -> bool {
    match parameter_of(arg) {
        Some(p) => match p.default {
            Some(of) => of@ == "*"@,
            None => true,
        },
        None => true,
    }
}

/// The same of each of some arguments.
pub open spec fn all_settled(of: Seq<Arg>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> settled(#[trigger] of[i])
}

/// Whether none of some arguments is a parameter. A field that a parameter names is the
/// default's, or none where the vendor gives `*` ([`field_named`]): a filter of such a
/// field is the vendor's.
pub open spec fn no_parameters(of: Seq<Arg>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> parameter_of(#[trigger] of[i]) is None
}

/// Whether the field that a filter is given is none that a parameter names.
pub open spec fn plain_field(args: Seq<(Text, Arg)>) -> bool {
    argument(args, "field"@) matches Some(arg) ==> parameter_of(arg) is None
}

/// Whether an argument that is a text is written out where it is given: a parameter of a
/// saved search is not, whose expression, array or limit is known when the query runs.
pub open spec fn written_out(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> bool {
    argument(args, name) matches Some(arg) ==> parameter_of(arg) is None && literal(q, arg) is Some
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
/// is neither `true` nor `false`, as a parameter of a saved search is not.
pub open spec fn flag(q: Asked, args: Seq<(Text, Arg)>, name: Text, left_out: bool) -> Option<
    bool,
> {
    match argument(args, name) {
        None => Some(left_out),
        Some(arg) => if parameter_of(arg) is Some {
            None
        } else if literal(q, arg) == Some("true"@) {
            Some(true)
        } else if literal(q, arg) == Some("false"@) {
            Some(false)
        } else {
            None
        },
    }
}

/// Whether a name has a backtick at each end, and something between.
pub open spec fn ticked(name: Text) -> bool {
    name.len() >= 2 && name[0] == '`' && name.last() == '`'
}

/// A name without the backticks around it, where they are around the whole
/// name: ``"`x`[]"`` is the array `x`. syntax-array quotes a part of an array's
/// name so (``user.`e-mail`[]`` is `user.e-mail[0]`, …), which this does not
/// read: such a name keeps its backticks here (plan task T6, #5245).
pub open spec fn unticked(name: Text) -> Text {
    if ticked(name) {
        name.subrange(1, name.len() - 1)
    } else {
        name
    }
}

/// A name as a field's, where it is one; none for one in backticks. Backticks
/// quote a name only in an array's name (syntax-array); a field's name with
/// special characters "must be enclosed in double quotes"
/// (syntax-datatypes-detail-fieldname), and no page says whether a function
/// that takes a field reads ``"`a b`"`` as `a b` or as written. That is the
/// vendor's.
pub open spec fn plain_name(name: Text) -> Option<Text> {
    if ticked(name) {
        None
    } else {
        Some(name)
    }
}

/// The field that an argument names. A parameter names one only by its default.
pub open spec fn field_named(q: Asked, arg: Arg) -> Option<Text> {
    let written = match literal(q, arg) {
        Some(s) => plain_name(s),
        None => None,
    };
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Parameter(p) => match p.default {
                Some(of) => if other(q, "parameter_default"@) {
                    None
                } else {
                    plain_name(of@)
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
/// Whether a text has `[]` in it.
pub open spec fn has_brackets(s: Text) -> bool {
    exists|i: int| 0 < i < s.len() && s[i - 1] == '[' && #[trigger] s[i] == ']'
}

/// The array that a text such as `a[]` names (syntax-array). Arrays in the elements of
/// another, `a[].b[]`, are read by the functions of nested arrays, and a name with
/// backticks around a part of it is read by no definition here ([`unticked`]).
pub open spec fn array_in(s: Text) -> Option<Text> {
    if s.len() >= 2 && s[s.len() - 2] == '[' && s.last() == ']' {
        let name = unticked(s.take(s.len() - 2));
        if name.len() == 0 || has_brackets(name) || name.contains('`') {
            None
        } else {
            Some(name)
        }
    } else {
        None
    }
}

/// The array that a call's `array` names, where it is written out.
pub open spec fn array_name(q: Asked, args: Seq<(Text, Arg)>) -> Option<Text> {
    match literal_of(q, args, "array"@) {
        Some(s) => if written_out(q, args, "array"@) {
            array_in(s)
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
    if q.cols.lists.contains(list_column(array)) {
        let items = listed(column(Value::Map(q.row), list_column(array)));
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
/// the query gives it. Free text there would search the element, or the event: no page
/// says which, so the event is out of reach.
pub open spec fn bound(q: Asked, var: Text, v: Value) -> Asked {
    Asked {
        cols: Layout {
            elements: q.cols.elements.insert(var, element_name(var)),
            around: q.cols.around.push(var),
            event: Event::Lost,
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
/// though only one value is given, you have to include the square-brackets". Without any
/// value, `[]`, no page says what it selects.
pub open spec fn in_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    match (
        field_of(q, args, "field"@),
        argument(args, "values"@),
        flag(q, args, "ignoreCase"@, false),
    ) {
        (Some(name), Some(values), Some(ignore)) => {
            let of = items_of(values);
            if is_array(values) && of.len() > 0 && literals(q, of) && all_settled(of)
                && plain_field(args) {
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

/// Whether a pattern matches one of the fields that some arguments name.
pub open spec fn in_a_field(q: Asked, of: Seq<Arg>, p: Text, case: Case) -> bool {
    exists|i: int|
        0 <= i < of.len() && text_matches(field(q, field_named(q, #[trigger] of[i])->0), p, case)
}

/// `wildcard()` (functions-wildcard): without a field, `*<pattern>*` on "the
/// entire, original, unmodified event"; with fields, "`field1=<pattern> OR
/// field2=<pattern>`". A field is matched whole where the case is ignored too: `horse` "is
/// equivalent to `animal=/\Ahorse\z/i`. Note that it is anchored", and only its stars make
/// `*h*rse*` "unanchored". With `includeEverythingOnAsterisk` and the pattern `*`, every
/// event. Where the event is gone, only `*` can be looked for in it.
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
            if !(argument(args, "pattern"@) matches Some(arg) && settled(arg)) {
                None
            } else if everything && p.len() > 0 && all_stars(p) {
                Some(true)
            } else if of.len() == 0 {
                if all_stars(p) || sent(q) is Some {
                    Some(free_text(q, p, case, at))
                } else {
                    None
                }
            } else if fields(q, of) && no_parameters(of) {
                Some(in_a_field(q, of, p, case))
            } else {
                None
            }
        },
        _ => None,
    }
}

/// `cidr()` "filters events based on IPv4 or IPv6 subnet ranges"
/// (functions-cidr). A list from a file is said by no definition here, and the
/// deprecated `negate` by no page clearly. Without any subnet, `[]`, no page says what it
/// keeps.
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
                if of.len() > 0 && literals(q, of) && all_settled(of) && plain_field(args) {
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

/// `test()`: it "evaluates an arbitrary expression as a boolean value", and in it
/// "unquoted strings are interpreted as field names" (functions-test), also behind
/// `expression=`. No page gives it an assignment, or an expression with attributes.
pub open spec fn test_said(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<bool>
    decreases room(depth), 1nat, 0nat,
{
    if depth + 1 >= DEPTH {
        None
    } else {
        match argument(args, "expression"@) {
            Some(arg) => if arg.is is Expr || arg.is is Word {
                Some(arg_truth(q, arg, depth + 1))
            } else {
                None
            },
            None => None,
        }
    }
}

/// The two texts of `text:contains()` and the like, as they stand to each other:
/// both are expressions. A side without a value has no text. A list is no "plain text,
/// field values, or results of an expression" (functions-text-contains).
pub open spec fn text_said(q: Asked, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> Option<bool>
    decreases room(depth), 1nat, 0nat,
{
    if depth + 1 >= DEPTH {
        None
    } else {
        match (argument(args, "string"@), argument(args, "substring"@)) {
            (Some(a), Some(b)) => if super::asks::is_list(a) || super::asks::is_list(b) {
                None
            } else {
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
/// filtered out". No page says what `!` makes of that. With `repeat=true` "multiple
/// matches yields multiple events", which no filter does. An expression that is not
/// written out, or that no module can say ([`read_pattern`]), is the vendor's.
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
        (Some(pattern), Some(name), Some(flags), Some(strict)) => if !captures::is_read(
            pattern,
            flags,
        ) || (!strict && negated) || flag(q, args, "repeat"@, false) != Some(false) || !written_out(
            q,
            args,
            "regex"@,
        ) || !written_out(q, args, "flags"@) || !written_out(q, args, "limit"@) || !plain_field(
            args,
        ) {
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
/// (functions-array-regex). It has no flag when it says none. The page says nothing of the
/// named groups of its expression, and an expression that is not written out, or that no
/// module can say, is the vendor's.
pub open spec fn array_regex_said(q: Asked, args: Seq<(Text, Arg)>) -> Option<bool> {
    let flags = if argument(args, "flags"@) is Some {
        literal_of(q, args, "flags"@)
    } else {
        Some(Seq::empty())
    };
    match (array_name(q, args), literal_of(q, args, "regex"@), flags) {
        (Some(array), Some(pattern), Some(flags)) => if captures::is_read(pattern, flags)
            && captures::groups_named(pattern).len() == 0 && written_out(q, args, "regex"@)
            && written_out(q, args, "flags"@) {
            Some(found_in_some(q, array, pattern, flags))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether an expression is found in some element of an array.
pub open spec fn found_in_some(q: Asked, array: Text, pattern: Text, flags: Text) -> bool {
    exists|i: int| (#[trigger] element(q, array, i)) matches Some(v) && found(q, v, pattern, flags)
}

/// The name that the elements of `array:exists()` go by: what `var` writes, and without
/// it that of the array, "input array name" (functions-array-exists).
pub open spec fn element_var(q: Asked, args: Seq<(Text, Arg)>, array: Text) -> Option<Text> {
    match argument(args, "var"@) {
        None => Some(array),
        Some(_) => if written_out(q, args, "var"@) {
            literal_of(q, args, "var"@)
        } else {
            None
        },
    }
}

/// `array:exists()`: "at least one element" passes the condition, "a
/// non-aggregate pipeline", by the name `var`, which is the array's without one
/// (functions-array-exists).
///
/// The condition is a filter, or a pipeline of filters each of which is said here
/// ([`condition_said`]): what another one makes of an element, no page says.
pub open spec fn exists_said(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<bool>
    decreases room(depth), 1nat, 0nat,
{
    if depth + 1 >= DEPTH {
        None
    } else {
        match (array_name(q, args), argument(args, "condition"@)) {
            (Some(array), Some(condition)) => match element_var(q, args, array) {
                Some(var) => if names_an_element(q, var) && condition_said(
                    bound(q, var, Value::Missing),
                    condition,
                    depth + 1,
                ) {
                    Some(some_meets(q, array, passed_by(q, var, condition, depth + 1)))
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        }
    }
}

/// Whether a name can be an element's: it is not empty, and no other name of the query
/// stands for an element that goes by it in the scope.
pub open spec fn names_an_element(q: Asked, var: Text) -> bool {
    &&& var.len() > 0
    &&& forall|other: Text| #[trigger]
        q.cols.elements.contains_key(other) && other != var ==> q.cols.elements[other]
            != element_name(var)
}

/// Whether it is said here what a call of a filter holds of, with no `!` before it.
pub open spec fn call_said(q: Asked, call: Call, depth: nat) -> bool
    decreases room(depth), 2nat, 0nat,
{
    &&& !call.stray
    &&& binds(call.name@, args_of(call))
    &&& said(q, call.name@, args_of(call), false, call.at, depth) is Some
}

/// Whether a filter's call in an expression holds. No page says where in an expression
/// the fields of a `regex()` with named groups would go: such a call is the vendor's.
pub open spec fn expression_holds(q: Asked, call: Call, depth: nat) -> bool
    decreases room(depth), 3nat, 0nat,
{
    if adds_fields(call) && depth < DEPTH {
        boxed_call(q, call.name@, args_of(call), call.at, depth) != call.negated
    } else {
        filtered(q, call.name@, args_of(call), call.stray, call.negated, call.at, depth)
    }
}

/// Whether it is said here what a stage of a condition makes of an element. One that adds
/// a field is no filter alone, and no page says where the field would go. "No page says
/// what `!` makes of" a `regex()` that keeps every event.
pub open spec fn step_said(q: Asked, step: Step, depth: nat) -> bool
    decreases room(depth), 3nat, 0nat,
{
    match step.is {
        Stage::Filter(of) => captures::named_groups(of, depth).len() == 0,
        Stage::Call(call) => !call.negated && call_said(q, call, depth) && !adds_fields(call),
        Stage::Not(call) => call_said(q, call, depth) && !adds_fields(call) && (call.name@
            == "regex"@ ==> flag(q, args_of(call), "strict"@, true) == Some(true)),
        _ => false,
    }
}

/// Whether it is of each of some stages.
pub open spec fn all_said(q: Asked, steps: Seq<Step>, depth: nat) -> bool
    decreases room(depth), 3nat, 1nat,
{
    forall|i: int| 0 <= i < steps.len() ==> step_said(q, #[trigger] steps[i], depth)
}

/// Whether a filter has named groups, whose fields it adds.
pub open spec fn adds_fields(call: Call) -> bool {
    call.name@ == "regex"@ && captures::regex_groups(call).len() > 0
}

/// Whether it is said here what a condition makes of an element: one call of a filter, or
/// a pipeline of stages that each are.
pub open spec fn condition_said(q: Asked, condition: Arg, depth: nat) -> bool
    decreases room(depth), 4nat, 0nat,
{
    condition.is matches Given::Expr(x) && match x.is {
        Kind::Subquery(Some(of)) => all_said(q, of.steps@, depth),
        Kind::Call(call) => is_filter(call.name@),
        _ => false,
    }
}

/// What a condition says of an element, which it calls `var`.
pub open spec fn passed_by(q: Asked, var: Text, condition: Arg, depth: nat) -> spec_fn(
    Value,
) -> bool
    decreases room(depth), 10nat, 0nat,
{
    |v: Value| passes_condition(bound(q, var, v), condition, depth)
}

/// Whether some element of an array is one that `meets` holds of.
pub open spec fn some_meets(q: Asked, array: Text, meets: spec_fn(Value) -> bool) -> bool {
    exists|i: int| (#[trigger] element(q, array, i)) matches Some(v) && meets(v)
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
        test_said(q, args, depth)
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

/// A call that is a box is asked by its name, told the event and the call's text
/// as a box of a form is ([`form_args`]), and the values of its arguments. Two
/// events whose arguments have the same values may so be answered apart, as
/// `cidr(field=x, file="nets.csv")` is where the field `x` differs.
pub open spec fn boxed_call(
    q: Asked,
    name: Text,
    args: Seq<(Text, Arg)>,
    at: ByteSpan,
    depth: nat,
) -> bool
    decreases room(depth), 1nat, 0nat,
{
    says_so(q.env, name, form_args(q, at) + arg_values(q, name, args, depth))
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
        unsaid(q, "filter"@, at) != negated
    } else {
        let of = if !stray && binds(name, args) {
            said(q, name, args, negated, at, depth)
        } else {
            None
        };
        match of {
            Some(b) => b != negated,
            None => boxed_call(q, name, args, at, depth) != negated,
        }
    }
}

} // verus!
