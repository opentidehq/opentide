//! What each expression and condition of ES|QL gives, apart from its lowering:
//! the profile (`data/catalogs/esql/mir/`), Elastic's pages and what
//! Elasticsearch 9.5.6 was measured to do, as definitions over the plain tree of
//! a query (`opentide_esql::reading`).
//!
//! An expression gives one value, `Missing` for a null. A condition gives one
//! truth value of three. A part that nobody computes is asked of the engine, by
//! its name and the values of its arguments. A function whose row of the profile
//! is a term or a test is [`by_row`]. A part that has no meaning here at all is
//! [`opaque`]. Aggregates and commands are not said here. Nothing here speaks of a
//! module, and the lowering is proved to say the same.
//!
//! Only ghost code: a normal build has none of it.
//!
//! # What this leaves out
//!
//! Each of these is known. The source named is Elasticsearch 9.5.6's, and the end
//! of the line says where an answer can differ.
//!
//! - Arithmetic with a whole literal that the engine moves to the other side of a
//!   comparison (`SimplifyComparisonsArithmetics.java`). `+`, `-` and `*` of whole
//!   numbers: past a type's range, where the sum overflows. `*` and `/` of doubles
//!   too (`MulDivSimplifier`), where the last digit differs: `d * 3 == 1` is
//!   `d == 1.0 / 3` to the engine, which `d` = 0.33333333333333337 does not meet.
//! - `x IS NULL AND …`, where it puts null for `x` in the other parts
//!   (`PropagateNullable.java`): under a `NOT`, where `x` is no column. For a column in a
//!   `WHERE` the reader writes that null.
//! - `x IN (FROM …)` whose query gives rows but only nulls or lists, in an `AND` or `OR`
//!   under a `NOT`: the engine has a null there before it reads a row ([`null_decides`]), and
//!   this file the truth of each row. The lowering asks the engine of such a run.
//! - Contradictions it finds between operands that are not columns
//!   (`PropagateEquals.java`, `CombineBinaryComparisons.java`): for a null.
//! - A null argument that makes a whole call null before a row is read, inside a
//!   call that reads the row (`FoldNull.java`): for a null.
//! - A field that one of several indices lacks
//!   (`ReplaceFieldWithConstantOrNull.java`): for a null.
//! - What `TO_LOWER(s) NOT LIKE "FOO"` gives after a `STATS` or a `LIMIT`
//!   (`ReplaceStringCasingWithInsensitiveRegexMatch.java`): under a `NOT`.
//! - A `$2` in `REPLACE` where the pattern has one group (`Replace.java`): the
//!   engine gives no value and this file a text, also without a `NOT`.
//! - Two contradicting texts of a column whose type only the mapping says, where
//!   the mapping gives it a type that compares them as neither texts, addresses,
//!   `true` and `false`, instants nor versions: `b == "yes" AND b == "no"` of a
//!   boolean, `d == "2020-01-01" AND d == "2021-01-01"` of a date, which is not
//!   folded (`PropagateEquals.java`): under a `NOT`.
//! - `:` and `MATCH` of a boolean column that the query computes, which the engine
//!   tests itself and there reads `"TRUE"` as `true`
//!   (`queryAsRuntimeSearchValue` of `Match.java`): for a text that is neither
//!   `true` nor `false`.
//! - An `unsigned_long` column, or a column the query made one, which this file
//!   takes for a `long`: a difference below zero is not null here
//!   (`NumericUtils.java`). And an `unsigned_long` past a `long`, which this file
//!   has no value for. `CASE` makes its later values `unsigned_long` where the
//!   first is one: measured on 9.5.6, `CASE(c, ul, -1)` is null where `c` is
//!   false, and this file gives -1.
//! - An `integer` column whose type the query does not say ("`integer` has 32
//!   bits"): past a type's range.
//! - A `CASE` or `COALESCE` whose first value that is not null is a column whose type
//!   only the mapping says, and a later value a whole number or another such column:
//!   where the mapping says `double`, the engine casts the whole number to a double
//!   (`ImplicitCasting` of `Analyzer.java`), and [`case_value`] does not know the
//!   type. Measured on 9.5.6: `CASE(c, x, 1)` of a `double` `x` is 1.0 where `c`
//!   is false, and `COALESCE(x, 5)` is 5.0 where `x` is null: for a whole number.
//!   So are the bounds of a `CLAMP`, `CLAMP_MIN` or `CLAMP_MAX` of such a column.
//! - A null part of an `AND` or `OR` that a comparison or a function of a `WHERE`
//!   holds, which the engine drops there too (`PruneFilters.java`): for a null. The reader
//!   drops one beside an `x IS NULL` and one that a function or a list makes of a `null`.
//! - `SUBSTRING` with a negative length, which fails the whole query where a row
//!   reaches it (`process` of `Substring.java` has no `warnExceptions`): this file
//!   gives null.
//! - A number or a boolean that an event has for a `keyword` field, beside a
//!   comparison, `LIKE` or `RLIKE`: the engine reads its text
//!   (`KeywordFieldMapper.java`) and this file the number.
//! - A constant that is not a literal in an `OR` of tests of one casing
//!   (`CombineDisjunctions.java` takes any constant): for a letter that is not
//!   ASCII, and for a text in the other case under a `NOT`.
//! - An `OR` of casings of one operand that is no column, written in two ways, is
//!   not seen to be one `IN` (`CombineDisjunctions.java` compares expressions):
//!   for a null or a letter that is not ASCII, and for a text in the other case
//!   under a `NOT`.
//! - `LIKE` of one pattern on a `TO_LOWER` or `TO_UPPER` in a `WHERE` that is not
//!   handed to the index (beside `LENGTH(s) > 100` in an `OR`, after a `LIMIT`, of
//!   a `CONCAT`): the engine folds every letter there, and this file those of
//!   ASCII: for the Kelvin sign and the long s.
//! - That `LIKE` in the `WHERE` of an aggregate, where the engine hands the condition to
//!   the index: every aggregate of the `STATS` has the same `WHERE`, there is no `BY` and
//!   no `LIMIT` before it. There it folds the letters of ASCII only, and this file every
//!   letter, which is right of each other `STATS`. Measured on 9.5.6: `STATS c = COUNT(*)
//!   WHERE TO_LOWER(s) LIKE "k*"` does not count the Kelvin sign: for the Kelvin sign and
//!   the long s.
//! - A column that an `EVAL` gave a constant stands for the constant
//!   (`PropagateEvalFoldables.java`), and only one of type `null` is seen to be
//!   one: for a null, under a `NOT`. (`EVAL f = false | WHERE TO_LOWER(s) IN
//!   ("k", "k") OR f` computes the `IN`: that `IN` is [`open_in`].)
//! - A fraction that a document holds for a field whose mapping is `integer` or
//!   `long`: the index keeps its whole part, cut toward zero (`coerce` of
//!   `NumberFieldMapper.java`), and this file reads the fraction. Measured on
//!   9.5.6: of `n` = 1.5, 2.7 and -1.5 `n + 1` is 2, 3 and 0, and `n == 1` holds
//!   of 1.5: for a fraction in a field of whole numbers.
//! - Two parts of an `AND` or `OR` under a `NOT` that come to one test of a
//!   casing only once both are rewritten, or that are one expression written in
//!   two ways (`semanticEquals`), which `BooleanSimplification.java` makes one
//!   test, while [`one_test`] looks for one part that the others come to as the
//!   query writes it ([`comes_to`]). Measured on 9.5.6: `NOT ((TO_LOWER(s) ==
//!   "A" OR false) AND NOT NOT TO_LOWER(s) == "A")` keeps no row without `s`,
//!   and this file keeps it: for a null, under a `NOT`.
//! - Two [`lone_in`]s of one value and one text in one query, both `IN` or
//!   both `NOT IN` once `== true` and the like are taken away, one that the
//!   engine computes and one it makes `==` of: [`open_in_of`] asks it one
//!   question for both. For a character that is not ASCII, and, where the
//!   casing does not leave the text as it is, for a null or a list: there the
//!   `==` is `false` and the computed one null.
//! - The sign of a zero: a `double` of the engine has `-0.0` beside `0.0`, and
//!   this file one zero. `BUCKET(n, -5)` of -3 is `-0.0` and of 0 is `0.0`, two
//!   groups of a `STATS` (`TO_STRING` gives `"-0.0"`), and `MV_UNION(0.0, -0.0)`
//!   keeps both: for a zero below zero. So do `MV_SORT([0.0, -0.0])`, which is
//!   `[-0.0, 0.0]`, and `LEAST(0.0, -0.0)`, which is `-0.0` in either order.
//!   `ATAN2(-0.0, -1)` is -π and `ATAN2(0, -0.0)` is π, and here π and 0.
//!   `CEIL(-0.5)` and `SIGNUM(-0.0)` are `-0.0`.
//! - A list of whole numbers that a document holds for a `double` field whose type
//!   the query does not say, in `CEIL`, `FLOOR` and `ROUND` without decimals: null to
//!   the engine, and here left as it is, which is right of an `integer` and a `long`
//!   ([`rounding_row`]). Measured on 9.5.6: `WHERE CEIL(d) IS NULL` finds `"d": [1, 2]`.
//! - `MV_AVG` of whole numbers whose sum is past a `long` or past 2^53, and of
//!   `double`s whose sum is past a `double` or loses digits on the way: the engine adds
//!   them as `double`s one by one. Measured on 9.5.6: of 9223372036854775807 and 1 it
//!   is 4.611686018427388E18, and here null; of 1e16, 1.0 and -1e16 it is 0.0, and
//!   here a third.
//! - `RIGHT` with a length near -2^31, where the engine's own subtraction overflows:
//!   `RIGHT("abc", -2147483648)` is `"abc"`, and here `""`.
//! - `MV_INTERSECTS(x, x)` of one column that a row has no value of: the engine gives
//!   `true`, and this file `false`, as both do of two columns that are null.
//! - The order of a list that an event has for a column, and what a list of texts repeats:
//!   the engine reads it from the index, which keeps it sorted, and of a `keyword` each
//!   text once, and this file has it as the event writes it. Measured on 9.5.6: of
//!   `"s": ["b", "a", "b"]` `s` is `["a", "b"]`, `MV_COUNT(s)` 2 and `MV_FIRST(s)` `"a"`,
//!   and here `["b", "a", "b"]`, 3 and `"b"`: for `MV_FIRST`, `MV_LAST`, `MV_CONCAT` and
//!   the like, and where a list is counted.
//! - A list of an event that is empty, or that holds a null: the index keeps
//!   neither. Measured on 9.5.6: of `"s": []` `MV_COUNT(s)` and
//!   `MV_CONCAT(s, ",")` are null, and here 0 and `""`; of `"s": ["a", null]`
//!   `s` is the one text `a`, and here a list of two.
//! - `+`, `-`, `*` and `/` of a `double` and a whole number past 2^53, which the
//!   engine makes a `double` first: `-9007199254740992.0 - l` of `l` =
//!   -9007199254740993 is 0.0, and here 1.0.
//! - Beside a boolean column that holds a list ([`folded`]), what the engine drops, takes
//!   together and puts in another order before it reads a row (`BooleanSimplification.java`,
//!   `PropagateEquals.java`, `CombineBinaryComparisons.java`, `CombineDisjunctions.java`) the
//!   reader writes into the plain tree (`sides.rs` of `opentide-esql`). Of 3,600 random `AND`
//!   and `OR`, 800 of them with functions, 3 differ from 9.5.6: for a constant that is not a
//!   literal (`1 == 1`, `COALESCE(null, true)`) where the column holds a list, and in one of
//!   them for tests that exclude each other in a function in a function.
//! - Beside such a column and two more parts, what an aggregate is given and the condition of
//!   one that is computed with (`COUNT(*) + 1 WHERE b OR c OR n == 1`): the engine puts the
//!   parts in the order of their hash codes (#5738), and here they stay as the query writes
//!   them. 22 of 250 random ones differ, and 3 of 360 without such a column, each for a part
//!   inside another that denies or repeats one outside it.
//! - An aggregate with a `WHERE` that a later `KEEP` or `DROP` takes away: the engine does not
//!   compute it, so where each other one has one condition, that is the query's `WHERE`, and
//!   here it is the aggregate's ([`super::stages::reads_only`]): for a null in an `OR`.
//! - The type of a list of numbers of several types, which is the widest one's,
//!   each item cast to it: `MV_FIRST([5, 2.0]) / 2` is 2.5, and here the whole
//!   5 is divided.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Compare, Expr, Kind, Like, Pipeline, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_kuery::reading::{Part, Reader};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    date_diff, date_part, different, extreme, rewritten, sorted, trimmed_end, trimmed_start,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, RealFunction, arithmetic, bin, divide, down, fraction, number, real_call,
    real_value, round,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, ascii_upper, cut, day_number, digits_value, find, fold, int_text, leading, read_number,
    regex_matches, starts, words,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Property, has, unicode_lower, unicode_space};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, keys, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Algorithm, Case, DateCount, DatePart, DateUnit, Dialect, Half, Quotient, Wildcards,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::in_lucene;
#[cfg(verus_keep_ghost)]
use crate::esql::value::{Ty, doubled};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{row_truth, row_value};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, plain, second, there};

verus! {

// The frame ----------------------------------------------------------------------
/// What an expression is asked of.
pub ghost struct Asked {
    /// What the engine answers where nothing here does.
    pub env: Env,
    /// The tokenizers a module declares by itself.
    pub own: Map<Text, Text>,
    /// The time of the run, which `NOW()` is.
    pub now: int,
    /// The events the query runs on, which a query in parentheses reads too.
    pub events: Seq<opentide_semantics::env::Event>,
    /// The text of the query.
    pub text: Text,
    /// The row.
    pub row: Record,
    /// What is known of its columns.
    pub cols: Columns,
}

/// What is known of the columns where an expression stands.
pub ghost struct Columns {
    /// The columns the query knows.
    pub known: Map<Text, Column>,
    /// Whether the index may have more.
    pub open: bool,
    /// Whether every index holds ECS documents.
    pub ecs: bool,
    /// Whether `@timestamp` is still the event's: `$time`.
    pub clock: bool,
}

/// One column.
pub ghost struct Column {
    /// Its name in the module's rows.
    pub stored: Text,
    /// Its type; `Unknown` for a `date_nanos`, since `Ty::Time` is `date` alone.
    pub ty: Ty,
    /// Whether it never holds a list.
    pub single: bool,
}

/// What a span of time is: "a number of milliseconds, seconds, minutes or
/// hours is a time, of days or weeks a period of days, of months or quarters one
/// of months, of years one of years" (`parseTemporalAmount` of 9.5.6).
pub ghost enum Span {
    /// Years.
    Years(int),
    /// Months, a quarter being three.
    Months(int),
    /// Days, a week being seven.
    Days(int),
    /// Nanoseconds.
    Clock(int),
}

// What only data says ------------------------------------------------------------
/// The expression that the profile's row of a function or an operator writes,
/// where it is a `term` or a `test`: what `data/catalogs/esql/mir/` has. `of` is
/// `function` or `operator`.
pub uninterp spec fn row_of(of: Text, name: Text) -> formal::Json;

/// Whether the profile has a row of these that is a `term` or a `test`.
pub uninterp spec fn row_written(of: Text, name: Text) -> bool;

/// Whether that row is a `test`.
pub uninterp spec fn row_is_test(of: Text, name: Text) -> bool;

/// The row that says what a function gives whose first argument has this type: its own, but
/// that `TO_LONG` and `TO_DOUBLE` of a column of dates count from 1970, which no row can tell
/// from a value alone (a `date_nanos` counts in nanoseconds).
pub open spec fn row_with(name: Text, first: Ty) -> (Text, Text) {
    if first is Time && name == "to_long"@ {
        ("operator"@, "to_long_date"@)
    } else if first is Time && name == "to_double"@ {
        ("operator"@, "to_double_date"@)
    } else {
        ("function"@, name)
    }
}

/// What that row gives for these values. A proof that needs the row itself reveals it: every
/// reading of a cast has it.
#[verifier::opaque]
pub open spec fn by_row_with(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    name: Text,
    first: Ty,
    args: Seq<Value>,
) -> Value {
    let (of, row) = row_with(name, first);
    by_row(e, own, now, of, row, args)
}

/// What a function or an operator gives whose row of the profile is a `term` or a
/// `test`, for these values of its arguments: the row is the definition, read as
/// [`crate::told::filled`] reads it.
pub open spec fn by_row(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    of: Text,
    name: Text,
    args: Seq<Value>,
) -> Value {
    if row_is_test(of, name) {
        as_value(row_truth(e, own, now, row_of(of, name), args))
    } else {
        row_value(e, own, now, row_of(of, name), args)
    }
}

/// The type ECS gives a field; `Unknown` where ECS has no field of this name,
/// and where it gives `date_nanos`.
#[verifier::opaque]
pub open spec fn ecs_type(name: Text) -> Ty {
    match ecs_word(name) {
        Some(word) => mapping_type(word),
        None => Ty::Unknown,
    }
}

/// The type of Elasticsearch's mapping that ECS gives a field; `None` where it has no
/// field of this name.
pub uninterp spec fn ecs_word(name: Text) -> Option<Text>;

/// The type of the language that a field with this type in the mapping has.
#[verifier::opaque]
pub open spec fn mapping_type(word: Text) -> Ty {
    if word == "boolean"@ {
        Ty::Bool
    } else if word == "integer"@ || word == "short"@ || word == "byte"@ {
        Ty::Int
    } else if word == "long"@ || word == "unsigned_long"@ {
        Ty::Long
    } else if word == "double"@ || word == "float"@ || word == "half_float"@ || word
        == "scaled_float"@ {
        Ty::Double
    } else if word == "keyword"@ || word == "constant_keyword"@ || word == "wildcard"@ || word
        == "text"@ || word == "match_only_text"@ {
        Ty::Text
    } else if word == "date"@ {
        Ty::Time
    } else if word == "date_nanos"@ {
        Ty::Unknown
    } else if word == "ip"@ {
        Ty::Ip
    } else if word == "version"@ {
        Ty::Version
    } else if word == "dense_vector"@ {
        Ty::Vector
    } else if word == "aggregate_metric_double"@ || word == "exponential_histogram"@ || word
        == "tdigest"@ {
        Ty::Summary
    } else {
        Ty::Other
    }
}

/// The instant, in nanoseconds since the epoch, that the engine reads a text as
/// where it stands beside a date; `None` where it reads none.
pub uninterp spec fn dated(text: Text) -> Option<int>;

/// Whether Lucene's automaton for a pattern is larger than the engine builds.
pub uninterp spec fn too_costly(pattern: Text) -> bool;

/// The clause that the text of a `KQL` is, as Kibana's query language is read;
/// `None` where it is not read.
pub uninterp spec fn kql_reading(text: Text) -> Option<Part>;

/// Whether a document meets the query of a `QSTR`: Lucene's query string, whose
/// meaning is not said here.
pub uninterp spec fn lucene_holds(e: Env, row: Record, text: Text) -> bool;

/// The values that the one column of a subquery has, in a run at a time and of these events.
pub uninterp spec fn one_column(
    e: Env,
    now: int,
    events: Seq<opentide_semantics::env::Event>,
    of: Pipeline,
) -> Seq<Value>;

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

// What is asked and what a row gives -----------------------------------------------
/// What the engine answers to a question, `Missing` where it gives none. Every
/// question of this file is put here.
pub open spec fn boxed(q: Asked, name: Text, args: Seq<Value>) -> Value {
    answer(q.env, name, args)
}

/// What a column holds of a value: "a list of one value is that value", and
/// where no value is left of a list it is null. A function of each value of a
/// field appends a null where it made none, and one value as it is
/// (`ToIntegerFromStringEvaluator.java`, `evalBlock`).
pub open spec fn held(v: Value) -> Value {
    if one(v) == Value::List(Seq::empty()) {
        Value::Missing
    } else {
        one(v)
    }
}

/// What a row of the profile that is a term or a test gives, `of` a function or
/// an operator. Every such row is read here. The row of a conversion maps a list,
/// also of one value, so this is what a column holds of it.
pub open spec fn of_row(q: Asked, of: Text, name: Text, args: Seq<Value>) -> Value {
    held(by_row(q.env, q.own, q.now, of, name, args))
}

/// What the engine is asked of a part that has no meaning here: a part too deep
/// to be read, a parameter, a name with a parameter, a text with an escape that
/// is not read. It is asked by the text the part is written with, of the event.
pub open spec fn opaque(q: Asked, of: Expr) -> Value {
    boxed(q, source_at(q.text, of.at), seq![Value::Map(visible(q.row))])
}

// Names ----------------------------------------------------------------------------
/// The name of a column in the module's rows: "`@timestamp` is $time".
pub open spec fn stored(cols: Columns, name: Text) -> Text {
    if cols.known.contains_key(name) {
        cols.known[name].stored
    } else if name == "@timestamp"@ && cols.clock {
        "$time"@
    } else {
        doubled(name)
    }
}

/// What the row has of a column. "A list of one value is that value."
pub open spec fn read(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), stored(q.cols, name)))
}

/// The open value of a column whose type only the mapping says.
pub open spec fn mapping_id(q: Asked, of: Expr) -> Text {
    match of.says {
        Says::Name(Some(n)) => "esql:mapping:"@ + stored(q.cols, n@),
        _ => "esql:mapping"@,
    }
}

/// The open value of the mapping that an order goes by: that of the left side, or
/// of the right one beside a text on the left.
pub open spec fn order_id(q: Asked, left: Expr, right: Expr) -> Text {
    if text_literal(left) is Some && text_literal(right) is None {
        mapping_id(q, right)
    } else {
        mapping_id(q, left)
    }
}

/// An operand's name in the open value of a division: its column, or `?`.
pub open spec fn operand_name(cols: Columns, of: Expr) -> Text {
    match of.says {
        Says::Name(Some(n)) => stored(cols, n@),
        _ => "?"@,
    }
}

// Literals -------------------------------------------------------------------------
/// The number that a literal writes, `-` before it or not.
pub open spec fn written_number(digits: Text, negative: bool) -> Value {
    let text = if negative {
        seq!['-'] + digits
    } else {
        digits
    };
    match read_number(text) {
        Some(v) => v,
        None => Value::Missing,
    }
}

/// The unit of a span, whatever its letter case.
pub open spec fn span_parts(many: int, unit: Text) -> Option<Span> {
    let u = fold(Case::Ascii, unit);
    if u == "millisecond"@ || u == "milliseconds"@ || u == "ms"@ {
        Some(Span::Clock(many * 1_000_000))
    } else if u == "second"@ || u == "seconds"@ || u == "sec"@ || u == "s"@ {
        Some(Span::Clock(many * 1_000_000_000))
    } else if u == "minute"@ || u == "minutes"@ || u == "min"@ || u == "m"@ {
        Some(Span::Clock(many * 60_000_000_000))
    } else if u == "hour"@ || u == "hours"@ || u == "h"@ {
        Some(Span::Clock(many * 3_600_000_000_000))
    } else if u == "day"@ || u == "days"@ || u == "d"@ {
        Some(Span::Days(many))
    } else if u == "week"@ || u == "weeks"@ || u == "w"@ {
        Some(Span::Days(7 * many))
    } else if u == "month"@ || u == "months"@ || u == "mo"@ {
        Some(Span::Months(many))
    } else if u == "quarter"@ || u == "quarters"@ || u == "q"@ {
        Some(Span::Months(3 * many))
    } else if u == "year"@ || u == "years"@ || u == "yr"@ || u == "y"@ {
        Some(Span::Years(many))
    } else {
        None
    }
}

/// The span that a text writes: a number, a sign before it or not, then a unit,
/// blanks around them. The engine strips the text before it reads it
/// (`parseTemporalAmount` of `EsqlDataTypeConverter.java` calls `strip()`), and
/// reads the number with `Integer.parseInt`, which takes a sign: `"3 days "`, `"
/// 3 days"` and `"-3 days"` are spans (cases). A text the engine refuses, such as
/// `"3days"`, has no meaning here, and what this gives for it does not matter.
pub open spec fn span_text(s: Text) -> Option<Span> {
    let text = trimmed_end(
        trimmed_start(s, |c: char| unicode_space(c)),
        |c: char| unicode_space(c),
    );
    let signed = text.len() > 0 && (text[0] == '-' || text[0] == '+');
    let number = if signed {
        text.skip(1)
    } else {
        text
    };
    let digits = leading(number);
    let unit = trimmed_start(number.skip(digits as int), |c: char| unicode_space(c));
    let many = digits_value(number.take(digits as int)) as int;
    if digits == 0 {
        None
    } else {
        span_parts(
            if signed && text[0] == '-' {
                -many
            } else {
                many
            },
            unit,
        )
    }
}

/// The span a span literal writes.
pub open spec fn span_literal(of: Expr) -> Option<Span> {
    match of.says {
        Says::Interval(n, u) => span_parts(digits_value(n@) as int, u@),
        _ => None,
    }
}

/// The text of a text literal.
pub open spec fn text_literal(of: Expr) -> Option<Text> {
    match of.says {
        Says::Text(Some(s)) => Some(s@),
        _ => None,
    }
}

/// The span that an expression writes: a literal, a text that a conversion to a
/// span reads, or either of them converted.
pub open spec fn span_of(of: Expr) -> Option<Span> {
    match of.says {
        Says::Interval(..) => span_literal(of),
        Says::Text(Some(s)) => span_text(s@),
        Says::Cast(x, _) => match x.says {
            Says::Interval(..) => span_literal(*x),
            Says::Text(Some(s)) => span_text(s@),
            _ => None,
        },
        Says::Call(c) => if (c.name@ == "to_dateperiod"@ || c.name@ == "to_timeduration"@)
            && c.args@.len() == 1 {
            match c.args@[0].says {
                Says::Interval(..) => span_literal(c.args@[0]),
                Says::Text(Some(s)) => span_text(s@),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// A span as a value. One of months has no fixed length: it stands for its
/// words where the engine is asked with it.
pub open spec fn span_value(span: Span, words: Text) -> Value {
    match span {
        Span::Days(d) => Value::Duration(d * 86_400_000_000_000),
        Span::Clock(n) => Value::Duration(n),
        _ => Value::Str(words),
    }
}

// Types ----------------------------------------------------------------------------
/// Whether a type is one of whole numbers.
pub open spec fn whole_type(t: Ty) -> bool {
    t is Int || t is Long
}

/// Whether a type is one of numbers.
pub open spec fn number_type(t: Ty) -> bool {
    t is Int || t is Long || t is Double
}

/// The type of a sum, difference, product, quotient or rest. Beside a `null`
/// it is the type of the other side (`commonType` of
/// `EsqlDataTypeConverter.java`), so `null + 1` is an `integer` null.
pub open spec fn joined_type(a: Ty, b: Ty) -> Ty {
    if a is Null {
        b
    } else if b is Null {
        a
    } else if a is Time || b is Time {
        Ty::Time
    } else if a is Span && b is Span {
        Ty::Span
    } else if a is Span || b is Span {
        // A time span adds to a date only, and where the other type is not known
        // that is a `date` or a `date_nanos`.
        Ty::Unknown
    } else if a is Double || b is Double {
        Ty::Double
    } else if a is Unknown || b is Unknown {
        Ty::Unknown
    } else if a is Long || b is Long {
        Ty::Long
    } else if a is Int && b is Int {
        Ty::Int
    } else {
        Ty::Other
    }
}

/// The type of a literal number: `integer` where it has 32 bits, `long` and
/// `unsigned_long` where it has 64, else `double` (`visitIntegerValue` of
/// `ExpressionBuilder.java`). A `-` before it is an operator, so `-2147483648`
/// is a `long`.
pub open spec fn number_literal_type(s: Text) -> Ty {
    if s.len() > 0 && leading(s) == s.len() && digits_value(s) <= 0x7fff_ffff {
        Ty::Int
    } else if s.len() > 0 && leading(s) == s.len() && digits_value(s) <= 0xffff_ffff_ffff_ffff {
        Ty::Long
    } else {
        Ty::Double
    }
}

/// The type `::name` gives a value of the type `of`.
pub open spec fn cast_type(name: Text, of: Ty) -> Ty {
    if name == "bool"@ || name == "boolean"@ {
        Ty::Bool
    } else if name == "int"@ || name == "integer"@ {
        Ty::Int
    } else if name == "long"@ || name == "unsigned_long"@ {
        Ty::Long
    } else if name == "double"@ {
        Ty::Double
    } else if name == "keyword"@ || name == "string"@ {
        Ty::Text
    } else if name == "date"@ || name == "datetime"@ {
        Ty::Time
    } else if name == "date_nanos"@ {
        // It keeps what a `date` loses, as a field of an unknown type may.
        Ty::Unknown
    } else if name == "time_duration"@ {
        Ty::Span
    } else if name == "ip"@ {
        Ty::Ip
    } else if name == "version"@ {
        Ty::Version
    } else if name == "dense_vector"@ {
        Ty::Vector
    } else if name == "aggregate_metric_double"@ || name == "exponential_histogram"@ || name
        == "tdigest"@ {
        Ty::Summary
    } else if name == "counter"@ || name == "gauge"@ {
        of
    } else {
        Ty::Other
    }
}

/// The function that `::name` calls (`types.toml`).
pub open spec fn cast_function(name: Text) -> Text {
    if name == "bool"@ || name == "boolean"@ {
        "to_boolean"@
    } else if name == "int"@ || name == "integer"@ {
        "to_integer"@
    } else if name == "keyword"@ || name == "string"@ {
        "to_string"@
    } else if name == "date"@ || name == "datetime"@ {
        "to_datetime"@
    } else if name == "date_period"@ {
        "to_dateperiod"@
    } else if name == "time_duration"@ {
        "to_timeduration"@
    } else if name == "geo_point"@ {
        "to_geopoint"@
    } else if name == "geo_shape"@ {
        "to_geoshape"@
    } else if name == "cartesian_point"@ {
        "to_cartesianpoint"@
    } else if name == "cartesian_shape"@ {
        "to_cartesianshape"@
    } else {
        "to_"@ + name
    }
}

/// The functions whose row of the profile is a `term` or a `test`.
pub open spec fn has_row(name: Text) -> bool {
    ||| name == "abs"@ || name == "ceil"@ || name == "floor"@ || name == "acos"@
    ||| name == "asin"@ || name == "atan"@ || name == "cos"@ || name == "sin"@ || name == "tan"@
    ||| name == "exp"@ || name == "atan2"@ || name == "sqrt"@ || name == "pow"@
    ||| name == "log10"@ || name == "signum"@ || name == "e"@ || name == "pi"@ || name == "tau"@
    ||| name == "clamp"@ || name == "clamp_max"@ || name == "clamp_min"@
    ||| name == "coalesce"@ || name == "concat"@ || name == "contains"@
    ||| name == "starts_with"@ || name == "ends_with"@ || name == "left"@ || name == "right"@
    ||| name == "length"@ || name == "byte_length"@ || name == "bit_length"@
    ||| name == "trim"@ || name == "ltrim"@ || name == "rtrim"@ || name == "split"@
    ||| name == "to_lower"@ || name == "to_upper"@ || name == "md5"@ || name == "sha1"@
    ||| name == "sha256"@ || name == "now"@ || name == "cidr_match"@
    ||| name == "mv_append"@ || name == "mv_avg"@ || name == "mv_concat"@
    ||| name == "mv_contains"@ || name == "mv_intersects"@ || name == "mv_count"@
    ||| name == "mv_dedupe"@ || name == "mv_intersection"@ || name == "mv_difference"@
    ||| name == "mv_first"@ || name == "mv_last"@ || name == "mv_min"@ || name == "mv_max"@
    ||| name == "mv_sum"@ || name == "to_string"@ || name == "to_text"@
    ||| name == "to_version"@ || name == "to_long"@ || name == "to_integer"@
    ||| name == "to_unsigned_long"@ || name == "to_double"@ || name == "to_boolean"@
    ||| name == "to_ip"@ || name == "to_datetime"@
}

/// The functions that keep a value between two others.
pub open spec fn clamps(name: Text) -> bool {
    name == "clamp"@ || name == "clamp_max"@ || name == "clamp_min"@
}

/// The type of a call of these: that of the first argument that has one, and of numbers of
/// more than one type the widest: `CLAMP_MIN(LENGTH(s), 1.5)` is a `double` on 9.5.6.
#[verifier::opaque]
pub open spec fn clamped_type(types: Seq<Ty>, first: Ty) -> Ty {
    if !(first is Int || first is Long || first is Unknown) {
        first
    } else if types.contains(Ty::Double) {
        Ty::Double
    } else if types.contains(Ty::Unknown) {
        Ty::Unknown
    } else if types.contains(Ty::Long) {
        Ty::Long
    } else {
        first
    }
}

/// The type a call gives, from the `gives` of its row, for the types of its
/// arguments. `first` is the type of the first argument that is not a null.
pub open spec fn call_type(name: Text, types: Seq<Ty>, first: Ty) -> Ty {
    let at = |i: int|
        if 0 <= i < types.len() {
            types[i]
        } else {
            Ty::Unknown
        };
    if name == "round"@ {
        // `ROUND(null, 2)` is a null.
        at(0)
    } else if name == "abs"@ || name == "ceil"@ || name == "floor"@ || name == "greatest"@ || name
        == "least"@ || name == "coalesce"@ || name == "mv_append"@ || name == "mv_dedupe"@ || name
        == "mv_intersection"@ || name == "mv_difference"@ || name == "mv_union"@ || name
        == "mv_first"@ || name == "mv_last"@ || name == "mv_min"@ || name == "mv_max"@ || name
        == "mv_sort"@ || name == "mv_slice"@ || name == "mv_sum"@ || name == "to_counter"@ || name
        == "to_gauge"@ {
        first
    } else if clamps(name) {
        clamped_type(types, first)
    } else if name == "acos"@ || name == "asin"@ || name == "atan"@ || name == "cos"@ || name
        == "sin"@ || name == "tan"@ || name == "exp"@ || name == "atan2"@ || name == "sqrt"@ || name
        == "pow"@ || name == "log"@ || name == "log10"@ || name == "signum"@ || name == "e"@ || name
        == "pi"@ || name == "tau"@ || name == "mv_avg"@ || name == "to_double"@ || name == "acosh"@
        || name == "asinh"@ || name == "atanh"@ || name == "cosh"@ || name == "sinh"@ || name
        == "tanh"@ || name == "cbrt"@ || name == "hypot"@ || name == "scalb"@ || name
        == "to_degrees"@ || name == "to_radians"@ {
        Ty::Double
    } else if name == "concat"@ || name == "left"@ || name == "right"@ || name == "substring"@
        || name == "trim"@ || name == "ltrim"@ || name == "rtrim"@ || name == "replace"@ || name
        == "split"@ || name == "to_lower"@ || name == "to_upper"@ || name == "url_decode"@ || name
        == "from_base64"@ || name == "reverse"@ || name == "hash"@ || name == "md5"@ || name
        == "sha1"@ || name == "sha256"@ || name == "repeat"@ || name == "space"@ || name
        == "to_base64"@ || name == "url_encode"@ || name == "url_encode_component"@ || name
        == "json_extract"@ || name == "chunk"@ || name == "field_extract"@ || name == "date_format"@
        || name == "day_name"@ || name == "month_name"@ || name == "mv_concat"@ || name
        == "to_string"@ || name == "to_text"@ {
        Ty::Text
    } else if name == "length"@ || name == "byte_length"@ || name == "bit_length"@ || name
        == "locate"@ || name == "date_diff"@ || name == "mv_count"@ || name == "to_integer"@ {
        Ty::Int
    } else if name == "date_extract"@ || name == "to_long"@ || name == "to_unsigned_long"@ {
        Ty::Long
    } else if name == "contains"@ || name == "starts_with"@ || name == "ends_with"@ || name
        == "cidr_match"@ || name == "mv_contains"@ || name == "mv_intersects"@ || name
        == "to_boolean"@ || name == "match"@ || name == "match_phrase"@ || name == "kql"@ || name
        == "qstr"@ {
        Ty::Bool
    } else if name == "now"@ || name == "date_parse"@ || name == "to_datetime"@ || name
        == "tbucket"@ {
        Ty::Time
    } else if name == "date_trunc"@ {
        at(1)
    } else if name == "bucket"@ {
        if at(0) is Time || at(1) is Span {
            Ty::Time
        } else if number_type(at(0)) {
            Ty::Double
        } else {
            Ty::Unknown
        }
    } else if name == "to_ip"@ {
        Ty::Ip
    } else if name == "to_version"@ {
        Ty::Version
    } else if name == "to_dateperiod"@ {
        Ty::Other
    } else if name == "to_timeduration"@ {
        Ty::Span
    } else if name == "to_dense_vector"@ {
        Ty::Vector
    } else if name == "to_aggregate_metric_double"@ || name == "to_exponential_histogram"@ || name
        == "to_tdigest"@ {
        Ty::Summary
    } else {
        Ty::Unknown
    }
}

/// What the engine knows of the type of a column.
pub open spec fn column_type(cols: Columns, name: Text) -> Ty {
    if cols.known.contains_key(name) {
        cols.known[name].ty
    } else if name == "@timestamp"@ && cols.clock {
        Ty::Time
    } else if cols.ecs {
        ecs_type(name)
    } else {
        Ty::Unknown
    }
}

/// What the engine knows of the type of an expression; `Unknown` where only the
/// mapping does.
pub open spec fn type_of(cols: Columns, of: Expr) -> Ty
    decreases of, 2nat, 0nat,
{
    match of.says {
        Says::Null => Ty::Null,
        Says::Bool(_) => Ty::Bool,
        Says::Number(s) => number_literal_type(s@),
        Says::Text(_) => Ty::Text,
        Says::Interval(..) => match span_literal(of) {
            Some(Span::Days(_)) | Some(Span::Clock(_)) => Ty::Span,
            _ => Ty::Other,
        },
        Says::List(items) => if items@.len() > 0 {
            type_of(cols, items@[0].1)
        } else {
            Ty::Unknown
        },
        Says::Name(Some(n)) => column_type(cols, n@),
        Says::Minus(x) => type_of(cols, *x),
        Says::Chain(first, rest) => chain_type(cols, of, rest@.len()),
        Says::Cast(x, t) => cast_type(t@, type_of(cols, *x)),
        Says::Call(c) => call_of(c.name@, types_to(cols, of, c.args@.len())),
        Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::In(..)
        | Says::InQuery(..)
        | Says::InTuples(..)
        | Says::IsNull(..)
        | Says::Like(_)
        | Says::Match(..) => Ty::Bool,
        _ => Ty::Unknown,
    }
}

/// The type a call gives for the types of its arguments. `CASE` gives the type of
/// its values, which stand second, fourth and so on, and last.
pub open spec fn call_of(name: Text, types: Seq<Ty>) -> Ty {
    let values = if name == "case"@ {
        Seq::new(
            types.len(),
            |i: int|
                if i % 2 == 1 || i == types.len() - 1 {
                    types[i]
                } else {
                    Ty::Null
                },
        )
    } else {
        types
    };
    let known = values.filter(|t: Ty| !(t is Null));
    let first = if known.len() > 0 {
        known[0]
    } else {
        Ty::Null
    };
    if name == "case"@ {
        first
    } else {
        call_type(name, types, first)
    }
}

/// The type of the argument of a call at `i`.
pub open spec fn type_at(cols: Columns, of: Expr, i: int) -> Ty
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::Call(c) => if 0 <= i < c.args@.len() {
            type_of(cols, c.args@[i])
        } else {
            Ty::Unknown
        },
        _ => Ty::Unknown,
    }
}

/// The types of the first `n` arguments of a call.
pub open spec fn types_to(cols: Columns, of: Expr, n: nat) -> Seq<Ty>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        types_to(cols, of, (n - 1) as nat).push(type_at(cols, of, n - 1))
    }
}

/// The type of a chain's first `n` steps.
pub open spec fn chain_type(cols: Columns, of: Expr, n: nat) -> Ty
    decreases of, 1nat, n,
{
    match of.says {
        Says::Chain(first, rest) => if n == 0 || n > rest@.len() {
            type_of(cols, *first)
        } else {
            joined_type(chain_type(cols, of, (n - 1) as nat), type_of(cols, rest@[n - 1].1))
        },
        _ => Ty::Unknown,
    }
}

/// Whether an expression never gives a list, for certain.
pub open spec fn single(cols: Columns, of: Expr) -> bool
    decreases of, 2nat, 0nat,
{
    match of.says {
        Says::List(items) => items@.len() == 1,
        Says::Name(Some(n)) => if cols.known.contains_key(n@) {
            cols.known[n@].single
        } else {
            n@ == "@timestamp"@ && cols.clock
        },
        // "The conversions take it whole."
        Says::Cast(x, _) => single(cols, *x),
        // With decimals `ROUND` is a function of one value.
        Says::Call(c) => (c.name@ == "round"@ && c.args@.len() == 2) || call_single(
            c.name@,
            singles_to(cols, of, c.args@.len()),
            type_of(cols, of),
        ),
        _ => true,
    }
}

/// Whether a call never gives a list: `each` says that no argument it can give
/// does, and `gives` is its type.
pub open spec fn call_single(name: Text, each: bool, gives: Ty) -> bool {
    if name == "coalesce"@ || name == "case"@ || name == "to_string"@ || name == "to_text"@ || name
        == "to_version"@ || name == "to_long"@ || name == "to_integer"@ || name
        == "to_unsigned_long"@ || name == "to_double"@ || name == "to_boolean"@ || name == "to_ip"@
        || name == "to_datetime"@ || name == "to_date_nanos"@ || name == "to_lower"@ || name
        == "to_upper"@ {
        each
    } else if name == "ceil"@ || name == "floor"@ || name == "round"@ {
        // Of a whole list each gives the list itself; of doubles, null.
        each || gives is Double
    } else if name == "split"@ || name == "mv_append"@ || name == "mv_dedupe"@ || name
        == "mv_intersection"@ || name == "mv_difference"@ || name == "mv_union"@ || name
        == "mv_sort"@ || name == "mv_slice"@ || name == "field_extract"@ {
        false
    } else {
        // A function of one value, or one value of a list. What a box gives may
        // be a list.
        has_row(name) || name == "log"@ || name == "greatest"@ || name == "least"@ || name
            == "substring"@ || name == "locate"@ || name == "replace"@ || name == "hash"@ || name
            == "date_diff"@ || name == "date_extract"@ || name == "date_format"@ || name
            == "date_parse"@ || name == "date_trunc"@ || name == "bucket"@ || name == "tbucket"@
            || name == "day_name"@ || name == "month_name"@ || name == "to_dateperiod"@ || name
            == "to_timeduration"@ || name == "match"@ || name == "match_phrase"@ || name == "kql"@
            || name == "qstr"@
    }
}

/// Whether the argument of a call at `i` gives no list, or is never what the call
/// gives: a condition of `CASE`.
pub open spec fn single_at(cols: Columns, of: Expr, i: int) -> bool
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::Call(c) => 0 <= i < c.args@.len() && (c.name@ != "case"@ || i % 2 == 1 || i
            == c.args@.len() - 1) ==> single(cols, c.args@[i]),
        _ => true,
    }
}

/// [`single_at`] of each of the first `n` arguments.
pub open spec fn singles_to(cols: Columns, of: Expr, n: nat) -> bool
    decreases of, 1nat, n,
{
    n == 0 || (singles_to(cols, of, (n - 1) as nat) && single_at(cols, of, n - 1))
}

// Dates, addresses and texts beside them -------------------------------------------
/// "A date loses what is past its milliseconds."
pub open spec fn millis(at: int) -> int {
    at / 1_000_000 * 1_000_000
}

/// An address as the IPv6 one it maps to: "an IPv4 address is ordered as the
/// IPv6 one it maps to".
pub open spec fn mapped(six: bool, n: nat) -> nat {
    if six {
        n
    } else {
        0xffff_0000_0000 + n
    }
}

/// The address a text writes, without a length of a prefix.
pub open spec fn addressed(s: Text) -> Option<Value> {
    match opentide_semantics::address::read_network(s) {
        Some((six, n, None)) => Some(Value::Ip(six, n)),
        _ => None,
    }
}

/// "A text the query writes beside a date, an address, a version or a boolean is
/// converted", to the type it stands beside. "For a boolean every text but
/// `true` is false."
pub open spec fn converted(beside: Ty, v: Value) -> Value {
    match v {
        Value::Str(s) => match beside {
            Ty::Time => match dated(s) {
                Some(at) => Value::Time(millis(at)),
                None => Value::Missing,
            },
            Ty::Ip => match addressed(s) {
                Some(address) => address,
                None => Value::Missing,
            },
            Ty::Bool => Value::Bool(fold(Case::Ascii, s) == "true"@),
            _ => v,
        },
        _ => v,
    }
}

/// The text a query writes, beside a value of a type that only the mapping says:
/// "where the field's type is not known and the text reads as either, the test
/// asks for each type". Beside a boolean every text is one: `true` in any letter
/// case is true and any other is false (`processBinaryOperator` and `processIn`
/// of `Analyzer.java`, `stringToBoolean` of `EsqlDataTypeConverter.java`).
pub open spec fn beside_unknown(value: Value, text: Text) -> Value {
    match one(value) {
        Value::Time(_) => match dated(text) {
            Some(at) => Value::Time(millis(at)),
            None => Value::Str(text),
        },
        Value::Ip(..) => match addressed(text) {
            Some(address) => address,
            None => Value::Str(text),
        },
        Value::Bool(_) => Value::Bool(fold(Case::Ascii, text) == "true"@),
        _ => Value::Str(text),
    }
}

// Comparisons ------------------------------------------------------------------------
/// The sign of a comparison, which names the question where the engine is asked.
pub open spec fn sign_of(op: Compare) -> Text {
    match op {
        Compare::Eq | Compare::Ne => "=="@,
        Compare::Lt => "<"@,
        Compare::Le => "<="@,
        Compare::Gt => ">"@,
        Compare::Ge => ">="@,
    }
}

/// The operator of the module's tests; `!=` is `==` under `not`.
pub open spec fn test_op(op: Compare) -> means::Op {
    match op {
        Compare::Eq | Compare::Ne => means::Op::Eq,
        Compare::Lt => means::Op::Lt,
        Compare::Le => means::Op::Le,
        Compare::Gt => means::Op::Gt,
        Compare::Ge => means::Op::Ge,
    }
}

/// The comparison with its sides changed.
pub open spec fn turned(op: Compare) -> Compare {
    match op {
        Compare::Eq => Compare::Eq,
        Compare::Ne => Compare::Ne,
        Compare::Lt => Compare::Gt,
        Compare::Le => Compare::Ge,
        Compare::Gt => Compare::Lt,
        Compare::Ge => Compare::Le,
    }
}

/// Two values under `==` or an order, `!=` being asked as `==`. "A comparison
/// ... gives null for a field of several", and for a null. "Numbers compare by
/// value", texts by their characters, addresses as IPv6 ones.
pub open spec fn meet(q: Asked, op: Compare, a: Value, b: Value) -> Truth {
    let (a, b) = (one(a), one(b));
    if a is Missing || b is Missing || a is List || b is List {
        Truth::Unknown
    } else {
        match (a, b) {
            (Value::Ip(p, x), Value::Ip(r, y)) => {
                let (x, y) = (mapped(p, x), mapped(r, y));
                said(
                    match op {
                        Compare::Eq | Compare::Ne => x == y,
                        Compare::Lt => x < y,
                        Compare::Le => x <= y,
                        Compare::Gt => x > y,
                        Compare::Ge => x >= y,
                    },
                )
            },
            _ => compare(q.env, q.own, plain(test_op(op), Case::Exact), a, b),
        }
    }
}

/// A truth value of two.
pub open spec fn said(b: bool) -> Truth {
    if b {
        Truth::True
    } else {
        Truth::False
    }
}

/// What the engine answers, as a condition: null is unknown. So is a text such as
/// `"yes"` in a column whose type only the mapping says: as a condition a
/// `keyword` is refused (`Not.java`, `BinaryLogic.java`), and a `boolean` field
/// refuses the document or, with `ignore_malformed`, has no value
/// (`parseCreateField` of `BooleanFieldMapper.java`).
pub open spec fn as_truth(v: Value) -> Truth {
    match one(v) {
        Value::Bool(b) => said(b),
        _ => Truth::Unknown,
    }
}

/// What a condition is as a value.
pub open spec fn as_value(t: Truth) -> Value {
    match t {
        Truth::True => Value::Bool(true),
        Truth::False => Value::Bool(false),
        Truth::Unknown => Value::Missing,
    }
}

/// Whether a text is a date with more than milliseconds: a `date` loses the rest
/// and a `date_nanos` does not.
pub open spec fn finer(s: Text) -> bool {
    dated(s) matches Some(at) && at != millis(at)
}

/// Whether the engine says how two sides compare, whatever the operator: "== and
/// != compare the whole vector, so they are a box too", and a finer text beside
/// a type only the mapping says is one instant for a `date` and another for a
/// `date_nanos`.
pub open spec fn asks_outright(ta: Ty, a_text: Option<Text>, tb: Ty, b_text: Option<Text>) -> bool {
    ||| ta is Vector || tb is Vector
    ||| ta is Unknown && a_text is None && (b_text matches Some(s) && finer(s))
    ||| tb is Unknown && b_text is None && (a_text matches Some(s) && finer(s))
}

/// Whether a `version` column may order a text otherwise than a `keyword` does. A
/// `version` orders the versions by their numbers (`"9" < "10"`), and what is no
/// version (`"1.2.x"`, `""`) by its characters, after every one that is. A version
/// begins with a digit, so a text whose first character comes after the digits
/// stands after all of them either way, and any other may not.
pub open spec fn version_ordered(s: Text) -> bool {
    s.len() == 0 || s[0] <= '9'
}

/// Whether only the mapping says in which order two sides are compared: both have
/// a type only it says, or one has and the other is a text that a `version` may order
/// otherwise ([`version_ordered`]). "A text that is a date or an address is that where the value is one."
pub open spec fn order_by_mapping(
    a: Value,
    ta: Ty,
    a_text: Option<Text>,
    b: Value,
    tb: Ty,
    b_text: Option<Text>,
) -> bool {
    ||| ta is Unknown && tb is Unknown
    ||| ta is Unknown && a_text is None && (b_text matches Some(s) && version_ordered(s)
        && beside_unknown(a, s) is Str)
    ||| tb is Unknown && b_text is None && (a_text matches Some(s) && version_ordered(s)
        && beside_unknown(b, s) is Str)
}

/// `==` or an order between two values as the query writes them, each beside the
/// other's type, `!=` being asked as `==`. `a_text` and `b_text` are the texts of
/// the sides that are text literals, and `left` is the open value of the mapping
/// that an order goes by ([`order_id`]).
#[verifier::opaque]
pub open spec fn compared(
    q: Asked,
    op: Compare,
    a: Value,
    ta: Ty,
    a_text: Option<Text>,
    b: Value,
    tb: Ty,
    b_text: Option<Text>,
    left: Text,
) -> Truth {
    let ordered = !(op is Eq || op is Ne);
    if asks_outright(ta, a_text, tb, b_text) {
        as_truth(boxed(q, sign_of(op), seq![a, b]))
    } else if ordered && (ta is Version || tb is Version) {
        // "The order of a `version` is a box."
        as_truth(boxed(q, sign_of(op), seq![a, b]))
    } else if ordered && order_by_mapping(a, ta, a_text, b, tb, b_text) && second(q.env, left) {
        // "Where a field's type is not known, which order it has is open."
        as_truth(boxed(q, sign_of(op), seq![a, b]))
    } else {
        match (a_text, b_text) {
            (None, Some(s)) if ta is Unknown => meet(q, op, a, beside_unknown(a, s)),
            (Some(s), None) if tb is Unknown => meet(q, op, beside_unknown(b, s), b),
            (None, Some(_)) => meet(q, op, a, converted(ta, b)),
            (Some(_), None) => meet(q, op, converted(tb, a), b),
            _ => meet(q, op, a, b),
        }
    }
}

// Letter case ------------------------------------------------------------------------
/// Whether an argument of a call is a value: neither `*` nor a map of options.
pub open spec fn is_value_argument(of: Expr) -> bool {
    !(of.says is Star || of.says is Options)
}

/// Whether an expression is `TO_LOWER(x)` or `TO_UPPER(x)` of an `x` that names a column.
/// Elasticsearch works out one of a constant before it reads a row, so what a test finds
/// there is a value like any (measured on 9.5.6).
pub open spec fn is_casing(of: Expr) -> bool {
    &&& of.has_name
    &&& of.says matches Says::Call(c) && (c.name@ == "to_lower"@ || c.name@ == "to_upper"@)
        && c.args@.len() == 1 && is_value_argument(c.args@[0])
}

/// The column that `TO_LOWER` and `TO_UPPER` are of, and the functions from the
/// outside in.
pub open spec fn cased_column(of: Expr) -> Option<(Seq<Text>, Text)>
    decreases of,
{
    match of.says {
        Says::Call(c) => if is_casing(of) {
            match column_name(c.args@[0]) {
                Some(name) => Some((seq![c.name@], name)),
                None => match cased_column(c.args@[0]) {
                    Some((functions, name)) => Some((seq![c.name@] + functions, name)),
                    None => None,
                },
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The one text all the patterns of a list match, where each matches that one
/// alone: the automaton of the list is that of the text, so such a `LIKE` or
/// `RLIKE` is `==` too (`exactMatch` of `AbstractStringPattern.java`,
/// `ReplaceRegexMatch.java`).
pub open spec fn one_text(patterns: Seq<Text>, regex: bool) -> Option<Text> {
    if patterns.len() > 0 && only_text(patterns[0], regex) is Some && forall|i: int|
        0 <= i < patterns.len() ==> only_text(#[trigger] patterns[i], regex) == only_text(
            patterns[0],
            regex,
        ) {
        only_text(patterns[0], regex)
    } else {
        None
    }
}

/// The casing that a condition tests for equality, and the texts: `==`, `IN`, and
/// patterns that are one text, which the engine writes as `==` before any other
/// rule (`ReplaceRegexMatch.java` is a substitution). The casing is of a column
/// or of anything else.
pub open spec fn tested_casing(of: Expr) -> Option<(Expr, Seq<Text>)> {
    match of.says {
        Says::Compare(Compare::Eq, left, right) => if is_casing(*left) && text_literal(
            *right,
        ) is Some {
            Some((*left, seq![text_literal(*right)->0]))
        } else if is_casing(*right) && text_literal(*left) is Some {
            Some((*right, seq![text_literal(*left)->0]))
        } else {
            None
        },
        Says::In(x, is_not, values) => if !is_not && is_casing(*x) && forall|i: int|
            0 <= i < values@.len() ==> text_literal(#[trigger] values@[i]) is Some {
            Some((*x, values@.map_values(|v: Expr| text_literal(v)->0)))
        } else {
            None
        },
        Says::Like(like) => if !like.is_not && patterns_read(like) && is_casing(*like.of)
            && one_text(pattern_texts(like), like.is_regex) is Some {
            Some((*like.of, seq![one_text(pattern_texts(like), like.is_regex)->0]))
        } else {
            None
        },
        _ => None,
    }
}

/// The casing of a column that a part of an `OR` tests for equality, and the
/// texts ([`tested_casing`]).
pub open spec fn cased_test(of: Expr) -> Option<((Seq<Text>, Text), Seq<Text>)> {
    match tested_casing(of) {
        Some((casing, texts)) => match cased_column(casing) {
            Some(column) => Some((column, texts)),
            None => None,
        },
        None => None,
    }
}

/// The casing functions from the outside in, and what they are of.
pub open spec fn cased_operand(of: Expr) -> Option<(Seq<Text>, Expr)>
    decreases of,
{
    match of.says {
        Says::Call(c) => if is_casing(of) {
            match cased_operand(c.args@[0]) {
                Some((functions, operand)) => Some((seq![c.name@] + functions, operand)),
                None => Some((seq![c.name@], c.args@[0])),
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The same for the casing of what is no column: the functions, what the query
/// writes under them, and the texts. Two are of one operand where the query
/// writes it with the same text.
pub open spec fn cased_other(q: Asked, of: Expr) -> Option<((Seq<Text>, Text), Seq<Text>)> {
    match tested_casing(of) {
        Some((casing, texts)) => if cased_column(casing) is None {
            match cased_operand(casing) {
                Some((functions, operand)) => Some(
                    ((functions, source_at(q.text, operand.at)), texts),
                ),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// [`one_of_several`] where the casing is of no column: `CombineDisjunctions.java`
/// joins the tests of one operand, whatever it is, so `TO_LOWER(CONCAT(a, b)) ==
/// "X" OR TO_LOWER(CONCAT(a, b)) == "Y"` is computed, and null where `a` is.
#[verifier::opaque]
pub open spec fn one_of_several_others(q: Asked, parts: Seq<Expr>, i: int) -> bool {
    &&& cased_other(q, parts[i]) matches Some((of, texts))
    &&& texts.len() == 1
    &&& exists|j: int| 0 <= j < parts.len() && tests_other(q, #[trigger] parts[j], of, texts[0])
}

/// Whether a part tests the same casing of the same operand for a text other than
/// `text`.
pub open spec fn tests_other(q: Asked, part: Expr, of: (Seq<Text>, Text), text: Text) -> bool {
    cased_other(q, part) matches Some((other, said)) && other == of && exists|k: int|
        0 <= k < said.len() && #[trigger] said[k] != text
}

/// Whether the part `i` of an `OR` tests for one text what another part tests
/// for another. The engine makes one `IN` of the two, and leaves it as it is when
/// it then rewrites `==` of a casing (`CombineDisjunctions.java` stands before
/// `ReplaceStringCasingWithInsensitiveEquals.java` in `operators()`), so
/// `TO_LOWER` is computed: in the case `TO_LOWER(s) == "k" OR TO_LOWER(s) ==
/// "foo"` the Kelvin sign is `k`.
#[verifier::opaque]
pub open spec fn one_of_several(parts: Seq<Expr>, i: int) -> bool {
    &&& cased_test(parts[i]) matches Some((of, texts))
    &&& texts.len() == 1
    &&& exists|j: int| 0 <= j < parts.len() && tests_another(#[trigger] parts[j], of, texts[0])
}

/// Whether a part of an `OR` tests the same casing for a text other than `text`.
pub open spec fn tests_another(part: Expr, of: (Seq<Text>, Text), text: Text) -> bool {
    cased_test(part) matches Some((other, said)) && other == of && exists|k: int|
        0 <= k < said.len() && #[trigger] said[k] != text
}

/// Whether a part tests the casing `of` for `text` and for no other.
pub open spec fn tests_only(part: Expr, of: (Seq<Text>, Text), text: Text) -> bool {
    cased_test(part) matches Some((other, said)) && other == of && said.len() > 0 && forall|k: int|
        0 <= k < said.len() ==> #[trigger] said[k] == text
}

/// Whether a condition is an `IN` or a `NOT IN` of a casing that says one text
/// twice or more: `TO_LOWER(s) IN ("k", "k")`.
pub open spec fn twice_in(of: Expr) -> bool {
    of.says matches Says::In(x, _, values) && is_casing(*x) && values@.len() > 1 && text_literal(
        values@[0],
    ) is Some && forall|k: int|
        0 <= k < values@.len() ==> text_literal(#[trigger] values@[k]) == text_literal(values@[0])
}

/// Whether a condition is a [`twice_in`], or one compared with `true` or `false`
/// by `==` or `!=`, on either side: `BooleanFunctionEqualsElimination.java`
/// makes the `IN` of `x == true` and `x != false`, and its `NOT` of `x == false`
/// and `x != true`, after `LiteralsOnTheRight.java`. Alone, as a whole condition
/// of a `WHERE` or a field of an `EVAL`, the engine computes it. Under `AND`,
/// `OR` or `NOT`, at any depth, `BooleanSimplification.java` may take what
/// stands around it away or not, and where an `OR` is left around an `IN`
/// `CombineDisjunctions.java` makes `==` of it (`createEquals`), which
/// `ReplaceStringCasingWithInsensitiveEquals.java` then rewrites: which of the
/// two it is depends on rules this file does not follow one by one
/// ([`open_in`]). Measured on 9.5.6: `c == 9 OR ((TO_LOWER(s) IN ("k", "k")) ==
/// true)` leaves the Kelvin sign out and `(TO_LOWER(s) IN ("k", "k")) == true`
/// keeps it (cases).
pub open spec fn lone_in(of: Expr) -> bool {
    twice_in(of) || match of.says {
        Says::Compare(op, left, right) => (op is Eq || op is Ne) && ((twice_in(*left)
            && right.says is Bool) || (twice_in(*right) && left.says is Bool)),
        _ => false,
    }
}

/// Whether a text has a character that is not ASCII. The `==` that ignores case
/// folds ASCII alone, and `TO_LOWER` and `TO_UPPER` fold every cased character,
/// also those that are no letter: Ⓐ is ⓐ to `TO_LOWER` and not to `==`
/// (cases).
pub open spec fn beyond_ascii(s: Text) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]) as u32 > 127
}

/// A [`twice_in`] of the casing `x` and the `values`, `NOT IN` where `is_not`,
/// under `AND`, `OR` or `NOT`. Both of its readings are allowed: the `IN`
/// computed, or the `==` that ignores the case of ASCII (for a `NOT IN`, `NOT`
/// of it). Where they give the same, this is it. Where they may not, the engine
/// is asked, by the value the casing is of and the text, a question of its own
/// for `IN` and for `NOT IN`:
/// - for a character that is not ASCII in the value or the text
///   ([`beyond_ascii`]): the Kelvin sign is `k` to `TO_LOWER` and no `k` to
///   `==`;
/// - for a value that is no text;
/// - where the casing does not leave the text as it is, for a null or a list:
///   the `==` is then `false` (`ReplaceStringCasingWithInsensitiveEquals.java`
///   makes `false` of it, and `IS NOT NULL` of its `NOT`) and the `IN` null. So
///   both an `IN` and a `NOT IN` are `false` or null there, as the answer is
///   null or not.
///
/// Measured on 9.5.6: `TO_LOWER(s) IN ("k", "k") AND (TO_LOWER(s) IN ("k", "k")
/// OR c == 1)` keeps the Kelvin sign and `c == 9 OR (TO_LOWER(s) IN ("k", "k")
/// AND true)` does not; `TO_LOWER(s) IN ("ⓐ", "ⓐ") AND true` keeps Ⓐ and `…
/// OR c == 9` does not; without `s`, `TO_UPPER(s) IN ("k", "k") OR c == 9` is
/// false and `TO_UPPER(s) NOT IN ("k", "k") OR c == 9` null (cases).
pub open spec fn open_in_of(q: Asked, x: Expr, is_not: bool, values: Seq<Expr>) -> Truth
    decreases x, 5nat, 0nat,
{
    let text = text_literal(values[0])->0;
    let v = one(uncased(q, x));
    let asked = as_truth(
        boxed(
            q,
            if is_not {
                "NOT IN in any case"@
            } else {
                "IN in any case"@
            },
            seq![v, Value::Str(text)],
        ),
    );
    if !unchanged(q, x, text) {
        match v {
            Value::Str(_) => negate_if(is_not, Truth::False),
            _ => match asked {
                Truth::Unknown => Truth::Unknown,
                _ => Truth::False,
            },
        }
    } else {
        match v {
            Value::Missing | Value::List(_) => Truth::Unknown,
            Value::Str(w) => if beyond_ascii(w) || beyond_ascii(text) {
                asked
            } else {
                negate_if(is_not, said(fold(Case::Ascii, w) == fold(Case::Ascii, text)))
            },
            _ => asked,
        }
    }
}

/// A [`lone_in`] under `AND`, `OR` or `NOT` ([`open_in_of`]): one compared with
/// `true` or `false` is the `IN` or its `NOT`, as
/// `BooleanFunctionEqualsElimination.java` writes it.
pub open spec fn open_in(q: Asked, of: Expr) -> Truth
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::In(x, is_not, values) => if twice_in(of) {
            open_in_of(q, *x, is_not, values@)
        } else {
            Truth::Unknown
        },
        Says::Compare(op, left, right) => if (op is Eq || op is Ne) && twice_in(*left)
            && right.says is Bool {
            match (left.says, right.says) {
                (Says::In(x, is_not, values), Says::Bool(b)) => open_in_of(
                    q,
                    *x,
                    is_not != ((op is Eq) != b),
                    values@,
                ),
                _ => Truth::Unknown,
            }
        } else if (op is Eq || op is Ne) && twice_in(*right) && left.says is Bool {
            match (right.says, left.says) {
                (Says::In(x, is_not, values), Says::Bool(b)) => open_in_of(
                    q,
                    *x,
                    is_not != ((op is Eq) != b),
                    values@,
                ),
                _ => Truth::Unknown,
            }
        } else {
            Truth::Unknown
        },
        _ => Truth::Unknown,
    }
}

/// What a part of `AND`, `OR` or `NOT` is to it: a [`lone_in`] is [`open_in`].
pub open spec fn part_truth(q: Asked, of: Expr) -> Truth
    decreases of, 7nat, 0nat,
{
    if lone_in(of) {
        open_in(q, of)
    } else {
        as_truth(value(q, of))
    }
}

/// Whether an `AND` or `OR` is left as one test of the casing `column` for
/// `text`: the same test said again (`BooleanSimplification.java`,
/// `CombineDisjunctions.java`) beside `false` in an `OR` and `true` in an `AND`.
/// A `NOT` then stands on that `==`.
pub open spec fn left_as(of: Expr, column: (Seq<Text>, Text), text: Text) -> bool {
    match of.says {
        Says::Any(parts) => (exists|i: int|
            0 <= i < parts@.len() && tests_only(#[trigger] parts@[i], column, text)) && forall|
            i: int,
        |
            0 <= i < parts@.len() ==> tests_only(#[trigger] parts@[i], column, text)
                || parts@[i].says == Says::Bool(false),
        Says::All(parts) => (exists|i: int|
            0 <= i < parts@.len() && tests_only(#[trigger] parts@[i], column, text)) && forall|
            i: int,
        |
            0 <= i < parts@.len() ==> tests_only(#[trigger] parts@[i], column, text)
                || parts@[i].says == Says::Bool(true),
        _ => false,
    }
}

/// Whether a condition is worked out to `to` before the rule that rewrites a
/// casing looks: it reads nothing and gives it (`ConstantFolding.java`).
pub open spec fn folds(q: Asked, of: Expr, to: bool) -> bool
    decreases of, 5nat, 0nat,
{
    row_free(of) && as_truth(value(q, of)) == said(to)
}

/// Whether `BooleanSimplification.java` makes the constant `to` of a condition.
/// It works from the inside out (`TransformDirection.UP`), after
/// `ConstantFolding.java` ([`folds`]): `NOT` of the other constant, an `AND` with
/// a `false` part or of `true` parts alone, an `OR` with a `true` part or of
/// `false` parts alone. So `c == 1 AND false`, `false AND c == 1` and `NOT (c ==
/// 1 OR true)` are `false` before any rule after it looks (cases). What
/// `PropagateEquals.java` finds, which runs after it, is not counted.
pub open spec fn simplified(q: Asked, of: Expr, to: bool) -> bool
    decreases of, 6nat, 0nat,
{
    folds(q, of, to) || match of.says {
        Says::Not(x) => simplified(q, *x, !to),
        Says::All(parts) => if to {
            forall|k: int| 0 <= k < parts@.len() ==> simplified(q, #[trigger] parts@[k], true)
        } else {
            exists|k: int| 0 <= k < parts@.len() && simplified(q, #[trigger] parts@[k], false)
        },
        Says::Any(parts) => if to {
            exists|k: int| 0 <= k < parts@.len() && simplified(q, #[trigger] parts@[k], true)
        } else {
            forall|k: int| 0 <= k < parts@.len() ==> simplified(q, #[trigger] parts@[k], false)
        },
        _ => false,
    }
}

/// Whether `BooleanSimplification.java` makes of a condition the one the query
/// writes as `text`: it is written so, or it is `NOT NOT` of it, or an `AND` of
/// it with itself and `true`s, or an `OR` of it with itself and `false`s
/// ([`simplified`]), from the inside out.
#[verifier::opaque]
pub open spec fn comes_to(q: Asked, of: Expr, text: Text) -> bool
    decreases of, 1nat, 0nat,
{
    source_at(q.text, of.at) == text || match of.says {
        Says::Not(x) => match x.says {
            Says::Not(y) => comes_to(q, *y, text),
            _ => false,
        },
        Says::All(parts) => (exists|k: int|
            0 <= k < parts@.len() && comes_to(q, #[trigger] parts@[k], text)) && forall|k: int|
            0 <= k < parts@.len() ==> comes_to(q, #[trigger] parts@[k], text) || simplified(
                q,
                parts@[k],
                true,
            ),
        Says::Any(parts) => (exists|k: int|
            0 <= k < parts@.len() && comes_to(q, #[trigger] parts@[k], text)) && forall|k: int|
            0 <= k < parts@.len() ==> comes_to(q, #[trigger] parts@[k], text) || simplified(
                q,
                parts@[k],
                false,
            ),
        _ => false,
    }
}

/// Whether one of the parts that a condition joins, an `AND`'s where `and` and an
/// `OR`'s else, comes to the condition written `text` ([`comes_to`]), through
/// `AND`s of `AND`s (`splitAnd` of `Predicates.java`) and `OR`s of `OR`s.
#[verifier::opaque]
pub open spec fn holds_part(q: Asked, of: Expr, text: Text, and: bool) -> bool
    decreases of, 2nat, 0nat,
{
    comes_to(q, of, text) || match of.says {
        Says::All(parts) => and && exists|k: int|
            0 <= k < parts@.len() && holds_part(q, #[trigger] parts@[k], text, and),
        Says::Any(parts) => !and && exists|k: int|
            0 <= k < parts@.len() && holds_part(q, #[trigger] parts@[k], text, and),
        _ => false,
    }
}

/// Whether `BooleanSimplification.java` takes a part of an `AND` (`and`) or of an
/// `OR` away beside the part written `text`: it is the constant that gives the
/// other back ([`simplified`]), it comes to that part ([`comes_to`]: `x OR x` is
/// `x`), or it holds that part the other way round and is absorbed: `x OR (x AND
/// y)` and `(y AND x) OR x` are `x`, `x AND (x OR y)` is `x` (`inCommon` with
/// nothing left on one side, `simplifyAndOr`). Measured on 9.5.6: `NOT
/// (TO_LOWER(s) == "A" OR (TO_LOWER(s) == "A" AND c == 1))` is `NOT TO_LOWER(s)
/// == "A"`, false without `s`.
#[verifier::opaque]
pub open spec fn gone_beside(q: Asked, part: Expr, text: Text, and: bool) -> bool
    decreases part, 7nat, 0nat,
{
    simplified(q, part, and) || comes_to(q, part, text) || match part.says {
        Says::All(parts) => !and && exists|k: int|
            0 <= k < parts@.len() && holds_part(q, #[trigger] parts@[k], text, true),
        Says::Any(parts) => and && exists|k: int|
            0 <= k < parts@.len() && holds_part(q, #[trigger] parts@[k], text, false),
        _ => false,
    }
}

/// [`left_as`], with every part that only gives its `AND` or `OR` back counted
/// out: a constant that is `true` in an `AND` and `false` in an `OR`
/// (`BooleanSimplification.java`, [`simplified`]). A null is not one: `PruneFilters.java`, which
/// drops it, stands after the rule of the casing in `operators()`. Where a part
/// is a [`lone_in`], it is not one test: that part is [`open_in`].
pub open spec fn where_left_as(q: Asked, of: Expr, column: (Seq<Text>, Text), text: Text) -> bool
    decreases of, 2nat, 0nat,
{
    left_beside(of, constant_sides(q, of, sides(of)), column, text)
}

/// The same, `gone` saying which parts are that constant.
pub open spec fn left_beside(
    of: Expr,
    gone: Seq<bool>,
    column: (Seq<Text>, Text),
    text: Text,
) -> bool {
    !(match of.says {
        Says::Any(parts) => exists|k: int| 0 <= k < parts@.len() && lone_in(#[trigger] parts@[k]),
        Says::All(parts) => exists|k: int| 0 <= k < parts@.len() && lone_in(#[trigger] parts@[k]),
        _ => false,
    }) && (left_as(of, column, text) || match of.says {
        Says::Any(parts) => (exists|i: int|
            0 <= i < parts@.len() && tests_only(#[trigger] parts@[i], column, text)) && forall|
            i: int,
        |
            0 <= i < parts@.len() ==> tests_only(#[trigger] parts@[i], column, text) || gone[i],
        Says::All(parts) => (exists|i: int|
            0 <= i < parts@.len() && tests_only(#[trigger] parts@[i], column, text)) && forall|
            i: int,
        |
            0 <= i < parts@.len() ==> tests_only(#[trigger] parts@[i], column, text) || gone[i],
        _ => false,
    })
}

/// The one test of a casing for equality that a condition comes down to.
pub ghost struct OneTest {
    /// What the casing is of.
    pub x: Value,
    /// The text it is compared with.
    pub text: Text,
    /// Whether the casing leaves that text as it is.
    pub kept: bool,
    /// The `NOT`s that an `== false` or a `!= true` left, which stay.
    pub made: nat,
    /// Whether one `NOT` of the query stands on it: 1 or 0, two being none.
    pub nots: nat,
}

/// The test that `casing == constant` is, `nots` saying whether it is `!=`.
pub open spec fn test_of(q: Asked, casing: Expr, x: Value, constant: Value, nots: nat) -> OneTest {
    OneTest { x, text: constant->Str_0, kept: unchanged(q, casing, constant->Str_0), made: 0, nots }
}

/// The test under `== to`, `!= to` where `ne`: `BooleanFunctionEqualsElimination.java`
/// takes the comparison away and puts a `NOT` for `false`, after the rule that
/// takes two `NOT`s away has run, so that `NOT` stays.
pub open spec fn compared_with_bool(t: OneTest, to: bool, ne: bool) -> OneTest {
    OneTest {
        made: t.made + t.nots + if to {
            0nat
        } else {
            1nat
        },
        nots: if ne {
            1
        } else {
            0
        },
        ..t
    }
}

/// The test with the query's `NOT` before it.
pub open spec fn under_not(t: OneTest) -> OneTest {
    OneTest {
        nots: if t.nots == 0 {
            1
        } else {
            0
        },
        ..t
    }
}

/// What a condition comes down to where it is one test of a casing once the rules
/// that run before `ReplaceStringCasingWithInsensitiveEquals.java` have been at
/// it (`operators()` of `LogicalPlanOptimizer.java`): `NOT NOT y` is `y`, a
/// part that `BooleanSimplification.java` takes away beside the test is gone
/// ([`gone_beside`]: a constant that gives the `AND` or `OR` back, also one it
/// works out from the inside, the same test, a part that holds the test and is
/// absorbed), a test said again is said once, and a condition beside `== true`
/// or `== false` stands for itself. So `NOT (TO_LOWER(s) == "A" OR (c == 1 AND
/// false))` is `s IS NOT NULL`, and `NOT (TO_LOWER(s) == "A" OR (c == 1 AND c ==
/// 2))`, which `PropagateEquals.java` folds only after, keeps every row (cases).
#[verifier::opaque]
pub open spec fn one_test(q: Asked, of: Expr) -> Option<OneTest>
    decreases of, 4nat, 0nat,
{
    match of.says {
        // First, because the solver (z3 4.16.0) crashed on the check that this ends with it last.
        Says::Not(x) => match one_test(q, *x) {
            Some(t) => Some(under_not(t)),
            None => None,
        },
        Says::Compare(op, left, right) => if !(op is Eq || op is Ne) {
            None
        } else {
            let ne = if op is Ne {
                1nat
            } else {
                0nat
            };
            if is_casing(*left) && row_free(*right) && value(q, *right) is Str {
                Some(test_of(q, *left, uncased(q, *left), value(q, *right), ne))
            } else if is_casing(*right) && row_free(*left) && value(q, *left) is Str {
                Some(test_of(q, *right, uncased(q, *right), value(q, *left), ne))
            } else if (folds(q, *right, true) || folds(q, *right, false)) && one_test(
                q,
                *left,
            ) is Some {
                Some(compared_with_bool(one_test(q, *left)->0, folds(q, *right, true), op is Ne))
            } else if (folds(q, *left, true) || folds(q, *left, false)) && one_test(
                q,
                *right,
            ) is Some {
                Some(compared_with_bool(one_test(q, *right)->0, folds(q, *left, true), op is Ne))
            } else {
                None
            }
        },
        Says::In(x, is_not, values) => if values@.len() == 1 && is_casing(*x) && row_free(
            values@[0],
        ) && value(q, values@[0]) is Str {
            Some(
                test_of(
                    q,
                    *x,
                    uncased(q, *x),
                    value(q, values@[0]),
                    if is_not {
                        1
                    } else {
                        0
                    },
                ),
            )
        } else {
            None
        },
        Says::Like(like) => if is_casing(*like.of) && patterns_read(like) && one_text(
            pattern_texts(like),
            like.is_regex,
        ) is Some {
            Some(
                test_of(
                    q,
                    *like.of,
                    uncased(q, *like.of),
                    Value::Str(one_text(pattern_texts(like), like.is_regex)->0),
                    if like.is_not {
                        1
                    } else {
                        0
                    },
                ),
            )
        } else {
            None
        },
        Says::All(parts) => {
            let alone = alone_tests(q, of, parts@.len());
            let i = one_so(alone);
            if 0 <= i < parts@.len() && alone[i] {
                one_test(q, parts@[i])
            } else {
                said_again(q, of)
            }
        },
        Says::Any(parts) => {
            let alone = alone_tests(q, of, parts@.len());
            let i = one_so(alone);
            if 0 <= i < parts@.len() && alone[i] {
                one_test(q, parts@[i])
            } else {
                said_again(q, of)
            }
        },
        _ => None,
    }
}

/// An index that is said to be so, where there is one. Which of several it is turns on what is
/// said alone.
pub open spec fn one_so(so: Seq<bool>) -> int {
    choose|i: int| 0 <= i < so.len() && #[trigger] so[i]
}

/// Whether the part at `i` of an `AND` or `OR` is one test of a casing beside which the engine
/// takes each other part away ([`gone_beside`]).
pub open spec fn alone_at(q: Asked, of: Expr, i: int) -> bool
    decreases of, 2nat, 1nat,
{
    match of.says {
        Says::All(parts) => 0 <= i < parts@.len() && one_test(q, parts@[i]) is Some && forall|
            j: int,
        |
            0 <= j < parts@.len() && j != i ==> gone_beside(
                q,
                #[trigger] parts@[j],
                source_at(q.text, parts@[i].at),
                true,
            ),
        Says::Any(parts) => 0 <= i < parts@.len() && one_test(q, parts@[i]) is Some && forall|
            j: int,
        |
            0 <= j < parts@.len() && j != i ==> gone_beside(
                q,
                #[trigger] parts@[j],
                source_at(q.text, parts@[i].at),
                false,
            ),
        _ => false,
    }
}

/// Which of the first `n` parts are so.
pub open spec fn alone_tests(q: Asked, of: Expr, n: nat) -> Seq<bool>
    decreases of, 3nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        alone_tests(q, of, (n - 1) as nat).push(alone_at(q, of, n - 1))
    }
}

/// The test of an `AND` or `OR` that says one test of a column twice or more.
#[verifier::opaque]
pub open spec fn said_again(q: Asked, of: Expr) -> Option<OneTest>
    decreases of, 3nat, 0nat,
{
    let gone = constant_sides(q, of, sides(of));
    if exists|column: (Seq<Text>, Text), text: Text| #[trigger]
        left_beside(of, gone, column, text) {
        let (column, text) = choose|column: (Seq<Text>, Text), text: Text| #[trigger]
            left_beside(of, gone, column, text);
        Some(
            OneTest {
                x: read(q, column.1),
                text,
                kept: keeps_case(q, column.0[0], text),
                made: 0,
                nots: 0,
            },
        )
    } else {
        None
    }
}

/// What the test is once the rule of the casing has written it: with a `NOT` on
/// it the innermost one is part of what is written, and the others stay.
pub open spec fn casing_truth(q: Asked, t: OneTest) -> Truth {
    let n = t.made + t.nots;
    let written = if t.kept {
        negate_if(n > 0, alike(q, t.x, t.text))
    } else if n > 0 {
        said(there(t.x))
    } else {
        Truth::False
    };
    negate_if(n > 0 && n % 2 == 0, written)
}

/// Whether the casing function `function` leaves a text as it is.
pub open spec fn keeps_case(q: Asked, function: Text, s: Text) -> bool {
    of_row(q, "function"@, function, seq![Value::Str(s)]) == Value::Str(s)
}

/// `NOT` of the test of the casing `column` for `text`, as `!=`.
pub open spec fn differs(q: Asked, column: (Seq<Text>, Text), text: Text) -> Truth {
    let x = read(q, column.1);
    if keeps_case(q, column.0[0], text) {
        not(alike(q, x, text))
    } else {
        said(there(x))
    }
}

/// Whether the casing function leaves a text as it is, so that some value can
/// be that text.
pub open spec fn unchanged(q: Asked, casing: Expr, s: Text) -> bool {
    casing.says matches Says::Call(c) && keeps_case(q, c.name@, s)
}

/// Whether a text has a letter that is not ASCII. The index and the compute
/// engine differ on the case of one, so a test that ignores case is then the
/// engine's to answer.
pub open spec fn foreign(s: Text) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]) as u32 > 127 && has(Property::Letter, s[i])
}

/// "`==` with TO_LOWER(x) or TO_UPPER(x) is written as the engine does it: x is
/// compared whatever the letter case of ASCII". `x` is what the casing is of.
/// With a letter that is not ASCII, in `x` or in the text, the engine is asked.
pub open spec fn alike(q: Asked, x: Value, s: Text) -> Truth {
    match one(x) {
        Value::Missing | Value::List(_) => Truth::Unknown,
        Value::Str(v) => if foreign(v) || foreign(s) {
            as_truth(boxed(q, "equal in any case"@, seq![one(x), Value::Str(s)]))
        } else {
            said(fold(Case::Ascii, v) == fold(Case::Ascii, s))
        },
        _ => Truth::False,
    }
}

/// `TO_LOWER(x) == "s"` and `!=`: "with a text in the other case `==` is false
/// and `!=` asks whether x has a value". `x` is what the casing is of.
pub open spec fn cased_equals(q: Asked, casing: Expr, x: Value, s: Text, negated: bool) -> Truth {
    if unchanged(q, casing, s) {
        negate_if(negated, alike(q, x, s))
    } else if negated {
        said(there(x))
    } else {
        Truth::False
    }
}

// Patterns ---------------------------------------------------------------------------
/// Whether a text matches a pattern of `RLIKE`: Lucene's dialect, on the whole
/// value.
pub open spec fn lucene_matches(pattern: Text, case: Case, s: Text) -> bool {
    regex_matches(Dialect::Lucene, pattern, Seq::empty(), case, Asks::Whole, s) matches Some(found)
        && found.len() > 0
}

/// Whether a pattern is read, and its automaton is one the engine builds.
pub open spec fn pattern_read(pattern: Text, case: Case) -> bool {
    !too_costly(pattern) && regex_matches(
        Dialect::Lucene,
        pattern,
        Seq::empty(),
        case,
        Asks::Whole,
        Seq::empty(),
    ) is Some
}

/// Whether a pattern matches every text: "a pattern of stars alone" for `LIKE`,
/// one that does "by its automaton" for `RLIKE`.
pub open spec fn matches_all(pattern: Text, regex: bool) -> bool {
    if regex {
        pattern_read(pattern, Case::Exact) && forall|s: Text| #[trigger]
            lucene_matches(pattern, Case::Exact, s)
    } else {
        pattern.len() > 0 && forall|i: int| 0 <= i < pattern.len() ==> #[trigger] pattern[i] == '*'
    }
}

/// Whether a pattern matches `w` and no other text.
pub open spec fn spells(pattern: Text, regex: bool, w: Text) -> bool {
    if regex {
        pattern_read(pattern, Case::Exact) && forall|s: Text| #[trigger]
            lucene_matches(pattern, Case::Exact, s) <==> s == w
    } else {
        forall|s: Text| #[trigger] glob_matches(pattern, Case::Exact, s) <==> s == w
    }
}

/// The one text a pattern matches, where it matches only one: such a `LIKE` or
/// `RLIKE` is `==`.
pub open spec fn only_text(pattern: Text, regex: bool) -> Option<Text> {
    if exists|w: Text| #[trigger] spells(pattern, regex, w) {
        Some(choose|w: Text| #[trigger] spells(pattern, regex, w))
    } else {
        None
    }
}

/// Whether a text matches a pattern of `LIKE`: "`*` any run, `?` one character,
/// `\` escapes", both sides in the letter case that `case` folds to.
pub open spec fn glob_matches(pattern: Text, case: Case, s: Text) -> bool {
    opentide_semantics::text::glob(
        fold(case, s),
        opentide_semantics::text::pieces(pattern, Wildcards::StarMark, case),
    )
}

/// One value against one pattern that does not match every text. A value that is
/// no text matches none.
pub open spec fn matches_one(q: Asked, v: Value, pattern: Text, regex: bool, case: Case) -> Truth {
    match one(v) {
        Value::Missing | Value::List(_) => Truth::Unknown,
        x => if regex && !pattern_read(pattern, case) {
            // "One whose automaton is too large is a box."
            as_truth(boxed(q, "RLIKE"@, seq![x, Value::Str(pattern)]))
        } else {
            match x {
                Value::Str(s) => said(
                    if regex {
                        lucene_matches(pattern, case, s)
                    } else {
                        glob_matches(pattern, case, s)
                    },
                ),
                _ => Truth::False,
            }
        },
    }
}

/// `LIKE` or `RLIKE` of a value with some patterns. "A pattern of stars alone,
/// or a list that has one, asks only whether there is a value, and is false
/// without one."
pub open spec fn like_plain(q: Asked, v: Value, patterns: Seq<Text>, regex: bool) -> Truth {
    if exists|i: int| 0 <= i < patterns.len() && matches_all(#[trigger] patterns[i], regex) {
        said(there(v))
    } else {
        any(patterns.map_values(|p: Text| matches_one(q, v, p, regex, Case::Exact)))
    }
}

/// Whether a text matches a pattern of `RLIKE` whatever the letter case: Lucene's
/// `RegExp`, told to ignore case, folds a letter and not the ends of a range
/// (`RLikePattern.java` of 9.5.6), as it does for EQL's `regex~`. "One whose automaton
/// is too large is a box."
pub open spec fn lucene_uncased(q: Asked, pattern: Text, v: Text) -> Truth {
    match in_lucene(pattern, true, v) {
        Some(found) if pattern_read(pattern, Case::Exact) => said(found),
        _ => as_truth(boxed(q, "RLIKE"@, seq![Value::Str(v), Value::Str(pattern)])),
    }
}

/// One value against one pattern that does not match every text, whatever the letter
/// case ([`matches_one`]).
pub open spec fn matches_folded(q: Asked, v: Value, pattern: Text, regex: bool) -> Truth {
    if regex {
        match one(v) {
            Value::Missing | Value::List(_) => Truth::Unknown,
            Value::Str(s) => lucene_uncased(q, pattern, s),
            _ => Truth::False,
        }
    } else {
        matches_one(q, v, pattern, false, Case::Ascii)
    }
}

/// `LIKE` or `RLIKE` of a value with some patterns, whatever the letter case of
/// ASCII ([`matches_folded`]). With a letter that is not ASCII, in the value or in a
/// pattern, the engine is asked of the value and the patterns (cases
/// `TO_LOWER(s) LIKE "k*"` and `LIKE ("k*","foo")`, where the value is the
/// Kelvin sign).
pub open spec fn matches_uncased(q: Asked, x: Value, patterns: Seq<Text>, regex: bool) -> Truth {
    match one(x) {
        Value::Str(v) if foreign(v) || exists|i: int|
            0 <= i < patterns.len() && foreign(#[trigger] patterns[i]) => as_truth(
            boxed(
                q,
                if regex {
                    "RLIKE"@
                } else {
                    "LIKE"@
                },
                seq![one(x)] + patterns.map_values(|p: Text| Value::Str(p)),
            ),
        ),
        _ => any(patterns.map_values(|p: Text| matches_folded(q, x, p, regex))),
    }
}

/// `LIKE` or `RLIKE` of `TO_LOWER(x)` or `TO_UPPER(x)`, `NOT` before it or not: a
/// pattern in the other case matches nothing, and where none is left the whole
/// is false, also for null; the others are matched against `x` whatever its
/// letter case. A pattern that is one text is `==`. `v` is the value of the
/// casing, `x` what it is of.
pub open spec fn like_cased(
    q: Asked,
    casing: Expr,
    v: Value,
    x: Value,
    patterns: Seq<Text>,
    regex: bool,
    negated: bool,
) -> Truth {
    let kept = patterns.filter(|p: Text| unchanged(q, casing, p));
    if exists|i: int| 0 <= i < patterns.len() && matches_all(#[trigger] patterns[i], regex) {
        negate_if(negated, said(there(v)))
    } else if one_text(patterns, regex) is Some {
        cased_equals(q, casing, x, one_text(patterns, regex)->0, negated)
    } else if kept.len() == 0 {
        negate_if(negated, Truth::False)
    } else {
        negate_if(negated, matches_uncased(q, x, kept, regex))
    }
}

/// A truth value, or its `not`.
pub open spec fn negate_if(negated: bool, t: Truth) -> Truth {
    if negated {
        not(t)
    } else {
        t
    }
}

/// Whether every pattern is a text that is read. A `LIKE` or `RLIKE` with any
/// other has no meaning here.
pub open spec fn patterns_read(of: Like) -> bool {
    forall|i: int| 0 <= i < of.patterns@.len() ==> text_literal(#[trigger] of.patterns@[i]) is Some
}

/// The texts of the patterns, which the language has as literals.
pub open spec fn pattern_texts(of: Like) -> Seq<Text> {
    of.patterns@.map_values(
        |p: Expr|
            match text_literal(p) {
                Some(s) => s,
                None => Seq::empty(),
            },
    )
}

/// `LIKE` and `RLIKE`, `NOT` before them or not, of the value `v`; `x` is what
/// `v` is the casing of, where it is one.
#[verifier::opaque]
pub open spec fn like_truth(q: Asked, of: Like, v: Value, x: Value, negated: bool) -> Truth {
    let patterns = pattern_texts(of);
    if is_casing(*of.of) {
        like_cased(q, *of.of, v, x, patterns, of.is_regex, negated)
    } else {
        negate_if(negated, like_plain(q, v, patterns, of.is_regex))
    }
}

// Lists of values ----------------------------------------------------------------------
/// `x IN (…)`: the comparisons with each value, so "s IN (\"a\", null) is unknown
/// for any s but a".
pub open spec fn among(each: Seq<Truth>) -> Truth {
    any(each)
}

/// `x IN (…)` of two values or more, `v` the value of `x` and `each` those of the
/// values. Where `==` with one of them is the engine's to say, it is asked once,
/// for the operand and every value.
#[verifier::opaque]
pub open spec fn in_list(
    q: Asked,
    x: Expr,
    values: Seq<Expr>,
    v: Value,
    each: Seq<Value>,
) -> Truth {
    if exists|i: int|
        0 <= i < values.len() && asks_outright(
            type_of(q.cols, x),
            text_literal(x),
            type_of(q.cols, #[trigger] values[i]),
            text_literal(values[i]),
        ) {
        as_truth(boxed(q, "=="@, seq![v] + each))
    } else {
        among(
            Seq::new(
                values.len(),
                |i: int|
                    compared(
                        q,
                        Compare::Eq,
                        v,
                        type_of(q.cols, x),
                        text_literal(x),
                        each[i],
                        type_of(q.cols, values[i]),
                        text_literal(values[i]),
                        mapping_id(q, x),
                    ),
            ),
        )
    }
}

/// `x IN (FROM …)`: "a null in it leaves a value that is not found unknown, and
/// nothing is in an empty one".
#[verifier::opaque]
pub open spec fn in_column(q: Asked, v: Value, values: Seq<Value>) -> Truth {
    any(values.map_values(|w: Value| meet(q, Compare::Eq, v, w)))
}

// Arithmetic -------------------------------------------------------------------------
/// "`integer` has 32 bits, and a result past its type is null." 64 bits are all
/// a value has. So a sum, difference, product or `-x` past its type is null
/// (`addExact`, `negateExact` and the like in `Add.java`, `Mul.java`, `Neg.java`).
pub open spec fn narrow(t: Ty, v: Value) -> Value {
    match v {
        Value::Int(n) => if t is Int && !(-0x8000_0000 <= n <= 0x7fff_ffff) {
            Value::Missing
        } else {
            v
        },
        _ => v,
    }
}

/// Whether a whole division is of the smallest number of its type by -1. It
/// gives that number again: the engine divides as Java does and looks for a zero
/// alone (`processInts` and `processLongs` of `Div.java`).
pub open spec fn wraps(t: Ty, a: Value, b: Value) -> bool {
    b == Value::Int(-1) && ((t is Int && a == Value::Int(-0x8000_0000)) || a == Value::Int(
        -0x8000_0000_0000_0000,
    ))
}

/// The sign of an operator, which names the question where the engine is asked.
pub open spec fn operator_sign(sign: Sign) -> Text {
    match sign {
        Sign::Plus => "+"@,
        Sign::Minus => "-"@,
        Sign::Times => "*"@,
        Sign::Over => "/"@,
        Sign::Modulo => "%"@,
    }
}

/// Whether the query writes an `unsigned_long`: a whole literal past a `long`, a
/// conversion to one, or arithmetic with one. A column says no such thing.
pub open spec fn written_unsigned(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Number(s) => number_literal_type(s@) is Long && digits_value(s@)
            > 0x7fff_ffff_ffff_ffff,
        Says::Cast(_, t) => t@ == "unsigned_long"@,
        Says::Call(c) => c.name@ == "to_unsigned_long"@,
        Says::Chain(first, rest) => written_unsigned(*first) || exists|i: int|
            0 <= i < rest@.len() && written_unsigned((#[trigger] rest@[i]).1),
        _ => false,
    }
}

/// Whether the first `n` steps of a chain give an `unsigned_long`.
pub open spec fn unsigned_after(first: Expr, rest: Seq<(Sign, Expr)>, n: nat) -> bool {
    written_unsigned(first) || exists|i: int|
        0 <= i < n && i < rest.len() && written_unsigned((#[trigger] rest[i]).1)
}

/// An `unsigned_long` has nothing below zero, so a difference there is null
/// (`unsignedLongSubtractExact` of `NumericUtils.java`).
pub open spec fn unsigned_floor(unsigned: bool, v: Value) -> Value {
    match v {
        Value::Int(n) => if unsigned && n < 0 {
            Value::Missing
        } else {
            v
        },
        _ => v,
    }
}

/// How two numbers divide: "Whole numbers divide to a whole number, cut toward
/// zero", any others do not; where only the mapping says which they are, it is
/// open, whole first.
pub open spec fn quotient(e: Env, ta: Ty, tb: Ty, name_a: Text, name_b: Text) -> Quotient {
    let names = if ta is Unknown && tb is Unknown {
        name_a + "/"@ + name_b
    } else if ta is Unknown {
        name_a
    } else {
        name_b
    };
    if ta is Double || tb is Double {
        Quotient::Real
    } else if (ta is Unknown || tb is Unknown) && second(e, "esql:whole_numbers:"@ + names) {
        Quotient::Real
    } else {
        Quotient::Truncate
    }
}

/// One operator between two values. A null or a list of several beside it gives
/// null.
#[verifier::opaque]
pub open spec fn operate(
    q: Asked,
    sign: Sign,
    a: Value,
    ta: Ty,
    name_a: Text,
    b: Value,
    tb: Ty,
    name_b: Text,
) -> Value {
    let (a, b) = (one(a), one(b));
    if a is Missing || b is Missing || a is List || b is List {
        Value::Missing
    } else if (a is Time && b is Str && tb is Other) || (b is Time && a is Str && ta is Other) {
        // "Months and years are a box."
        boxed(q, operator_sign(sign), seq![a, b])
    } else {
        let t = joined_type(ta, tb);
        match sign {
            // "Past 32 or 64 bits is null."
            Sign::Plus => narrow(t, arithmetic(Operation::Add, a, b)),
            Sign::Minus => narrow(t, arithmetic(Operation::Subtract, a, b)),
            Sign::Times => narrow(t, arithmetic(Operation::Multiply, a, b)),
            // "By zero it is null."
            Sign::Over => {
                let how = quotient(q.env, ta, tb, name_a, name_b);
                if how is Truncate && wraps(t, a, b) {
                    a
                } else {
                    narrow(t, divide(a, b, how))
                }
            },
            // The row's term: "-7 % 2 is -1, n % 0 is null".
            Sign::Modulo => narrow(t, of_row(q, "operator"@, "mod"@, seq![a, b])),
        }
    }
}

/// `-x`: the row's term, `0 - x`.
#[verifier::opaque]
pub open spec fn negated(q: Asked, t: Ty, x: Value) -> Value {
    match one(x) {
        Value::Missing | Value::List(_) => Value::Missing,
        Value::Duration(n) => Value::Duration(-n),
        v => narrow(t, of_row(q, "operator"@, "neg"@, seq![v])),
    }
}

// Functions --------------------------------------------------------------------------
/// The argument at a place as the query writes it.
pub open spec fn written(c: Call, i: int) -> Option<Expr> {
    if 0 <= i < c.args@.len() && is_value_argument(c.args@[i]) {
        Some(c.args@[i])
    } else {
        None
    }
}

/// The text the query writes at a place.
pub open spec fn written_text(c: Call, i: int) -> Option<Text> {
    match written(c, i) {
        Some(x) => text_literal(x),
        None => None,
    }
}

/// The whole number that an expression writes: a literal, `-` before it or not,
/// and `CEIL`, `FLOOR` or `ROUND` of one, which give a whole number as it is
/// (`toEvaluator` of `Ceil.java` and `Floor.java`, `Round.java`) and are worked
/// out before a row is read, so the engine takes them for constants.
pub open spec fn whole_written(x: Expr) -> Option<int>
    decreases x,
{
    match x.says {
        Says::Number(s) => match written_number(s@, false) {
            Value::Int(n) => Some(n),
            _ => None,
        },
        Says::Minus(y) => match y.says {
            Says::Number(s) => match written_number(s@, true) {
                Value::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        },
        Says::Call(c) => if (c.name@ == "ceil"@ || c.name@ == "floor"@ || c.name@ == "round"@)
            && c.args@.len() == 1 {
            whole_written(c.args@[0])
        } else {
            None
        },
        _ => None,
    }
}

/// The whole number the query writes at a place ([`whole_written`]).
pub open spec fn written_whole(c: Call, i: int) -> Option<int> {
    match written(c, i) {
        Some(x) => whole_written(x),
        None => None,
    }
}

/// Whether the query writes a number at a place.
pub open spec fn writes_number(c: Call, i: int) -> bool {
    written_whole(c, i) is Some || (written(c, i) matches Some(x) && (x.says is Number || (
    x.says matches Says::Minus(y) && y.says is Number)))
}

/// Whether a call has options.
pub open spec fn has_options(c: Call) -> bool {
    exists|i: int| 0 <= i < c.args@.len() && (#[trigger] c.args@[i]).says is Options
}

/// The name of the question for a function: its own in upper case.
pub open spec fn upper(name: Text) -> Text {
    name.map_values(|c: char| ascii_upper(c))
}

/// A function that nobody here computes: its question is its name in upper case
/// and the values of its arguments.
pub open spec fn call_box(q: Asked, c: Call, args: Seq<Value>) -> Value {
    boxed(q, upper(c.name@), args)
}

/// The arguments of a row's function: a text the query writes where the row
/// `takes` a date is converted.
pub open spec fn taken_args(name: Text, args: Seq<Value>) -> Seq<Value> {
    Seq::new(
        args.len(),
        |i: int|
            if (name == "date_diff"@ && i > 0) || (name == "date_extract"@ && i == 1) || name
                == "day_name"@ || name == "month_name"@ {
                converted(Ty::Time, args[i])
            } else {
                args[i]
            },
    )
}

/// `LOG`: "of the last argument, with the first of two as its `base` where the
/// query writes it as a number; else a box." It is undefined for 0, for less and
/// for base 1.
pub open spec fn log(q: Asked, c: Call, args: Seq<Value>) -> Value {
    if args.len() == 1 {
        real_call(RealFunction::Ln, one(args[0]), one(args[0]))
    } else if args.len() == 2 && writes_number(c, 0) {
        real_call(RealFunction::Log, one(args[1]), one(args[0]))
    } else {
        call_box(q, c, args)
    }
}

/// Whether an argument of `CIDR_MATCH` is a network that the query computes or reads. A list of
/// several is none: the function gives null for it.
pub open spec fn computed_network(of: Expr) -> bool {
    match of.says {
        Says::Null | Says::Text(_) => false,
        Says::List(items) => items@.len() == 1,
        _ => true,
    }
}

/// Whether `CIDR_MATCH` has such a network, and then the engine is asked. An address of IPv4 and
/// the one of IPv6 that it maps to are one to it, and so are their networks: `CIDR_MATCH(a,
/// CONCAT("::/0", ""))` holds of `10.0.0.1`, and with `EVAL w = "10.0.0.0/8"`, `CIDR_MATCH(a, w)`
/// of `::ffff:10.1.2.3`.
pub open spec fn computes_network(args: Seq<Expr>) -> bool {
    exists|i: int| 1 <= i < args.len() && computed_network(#[trigger] args[i])
}

/// The functions that round: `CEIL`, `FLOOR` and `ROUND`.
pub open spec fn rounds(name: Text) -> bool {
    name == "ceil"@ || name == "floor"@ || name == "round"@
}

/// Whether a rounding leaves its argument as it is: a null, or, where no decimals are
/// asked for, a whole number or a list of them (`EVALUATOR_IDENTITY` in `Round.java`).
pub open spec fn left_whole(t: Ty, several: bool) -> bool {
    t is Null || (whole_type(t) && !several)
}

/// The row of the profile that says what a rounding of anything else gives, by the type
/// of its first argument and, of `ROUND` with a second one, the decimals the query
/// writes: `None` where it writes none, or below 0, or, but for a whole number, above 15,
/// which is a box. Where only
/// the mapping says the type, a row looks at the value: a whole number is itself, and
/// without decimals so is a list of them. With decimals, `0` also, it is one value's
/// function, null of several (`toEvaluator` of `Round.java`, `RoundIntEvaluator.java`).
/// Of a `double` it is a `double`, however large.
pub open spec fn rounding_row(name: Text, t: Ty, several: bool, digits: Option<int>) -> Option<
    (Text, Text),
> {
    let open = t is Unknown;
    if !several {
        if name == "ceil"@ {
            Some(
                if open {
                    ("operator"@, "ceil_open"@)
                } else {
                    ("function"@, "ceil"@)
                },
            )
        } else if name == "floor"@ {
            Some(
                if open {
                    ("operator"@, "floor_open"@)
                } else {
                    ("function"@, "floor"@)
                },
            )
        } else {
            Some(
                (
                    "operator"@,
                    if open {
                        "round_open"@
                    } else {
                        "round_double"@
                    },
                ),
            )
        }
    } else {
        match digits {
            Some(d) if d >= 0 && whole_type(t) => Some(("operator"@, "round_whole"@)),
            Some(d) if 0 <= d <= 15 => Some(
                (
                    "operator"@,
                    if d == 0 {
                        if open {
                            "round_one_open"@
                        } else {
                            "round_double"@
                        }
                    } else if open {
                        "round_at_open"@
                    } else {
                        "round_at_double"@
                    },
                ),
            ),
            _ => None,
        }
    }
}

/// What such a row is given: the number, and the power of ten where there are decimals.
pub open spec fn rounding_args(t: Ty, v: Value, digits: Option<int>) -> Seq<Value> {
    match digits {
        Some(d) if 0 < d <= 15 && !whole_type(t) => seq![
            v,
            Value::Int(opentide_semantics::number::ten_to(d as nat) as int),
        ],
        _ => seq![v],
    }
}

/// `CEIL`, `FLOOR` and `ROUND`: the argument itself ([`left_whole`]), what the row for
/// its type gives ([`rounding_row`]), or a box.
pub open spec fn rounded(q: Asked, c: Call, t: Ty, args: Seq<Value>) -> Value {
    let several = args.len() == 2;
    let digits = if several {
        written_whole(c, 1)
    } else {
        None
    };
    if left_whole(t, several) {
        args[0]
    } else {
        match rounding_row(c.name@, t, several, digits) {
            Some((of, name)) => by_row(
                q.env,
                q.own,
                q.now,
                of,
                name,
                rounding_args(t, args[0], digits),
            ),
            None => call_box(q, c, args),
        }
    }
}

/// Every value of every argument.
pub open spec fn all_values(args: Seq<Value>) -> Seq<Value> {
    args.map_values(|v: Value| listed(v)).flatten()
}

/// `GREATEST` and `LEAST`: "null when an argument is null; else the greatest or
/// least of all values of all arguments. A box for addresses and versions, and
/// open where a field's type is not known." `unknown` is the open value of the
/// first argument of unknown type.
pub open spec fn furthest(
    q: Asked,
    c: Call,
    args: Seq<Value>,
    boxes: bool,
    unknown: Option<Text>,
    greatest: bool,
) -> Value {
    if exists|i: int| 0 <= i < args.len() && !there(#[trigger] args[i]) {
        Value::Missing
    } else if boxes || (unknown matches Some(id) && second(q.env, id)) {
        call_box(q, c, args)
    } else {
        extreme(all_values(args), greatest)
    }
}

/// The text a string function reads of a value. Of a column it is accepted for,
/// `keyword` or `text`, an event may have a number or a boolean: the field keeps
/// its text (`optimizedTextOrNull` in `parseCreateField` of
/// `KeywordFieldMapper.java`). The text of a fraction is as the document writes
/// it, which the value does not say.
pub open spec fn text_of(v: Value) -> Value {
    match one(v) {
        Value::Int(n) => Value::Str(int_text(n)),
        Value::Bool(b) => Value::Str(
            if b {
                "true"@
            } else {
                "false"@
            },
        ),
        Value::Str(s) => Value::Str(s),
        Value::Real(r) => Value::Real(r),
        _ => Value::Missing,
    }
}

/// `SUBSTRING`: "by code points, from 1; 0 is 1, and a negative start counts from
/// the end and stops at the first. A box where the query does not write the start
/// as a number."
pub open spec fn substring(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written_whole(c, 1) {
        Some(start) => match text_of(args[0]) {
            Value::Real(_) => call_box(q, c, args),
            Value::Str(s) => {
                let from = if start > 0 {
                    start - 1
                } else if start == 0 {
                    0
                } else {
                    s.len() + start
                };
                let from = between_ends(from, s.len() as int);
                if args.len() < 3 {
                    Value::Str(s.skip(from))
                } else {
                    match one(args[2]) {
                        Value::Int(n) if n >= 0 => Value::Str(
                            s.subrange(from, between_ends(from + n, s.len() as int)),
                        ),
                        _ => Value::Missing,
                    }
                }
            },
            _ => Value::Missing,
        },
        None => call_box(q, c, args),
    }
}

/// A place within a text or a list.
pub open spec fn between_ends(at: int, len: int) -> int {
    if at < 0 {
        0
    } else if at > len {
        len
    } else {
        at
    }
}

/// `LOCATE`: "counted from 1, and 0 where the text is not there. A box with a
/// start."
pub open spec fn locate(q: Asked, c: Call, args: Seq<Value>) -> Value {
    if args.len() > 2 {
        call_box(q, c, args)
    } else {
        match (text_of(args[0]), text_of(args[1])) {
            (Value::Real(_), _) | (_, Value::Real(_)) => call_box(q, c, args),
            (Value::Str(s), Value::Str(v)) => Value::Int(
                match find(s, v, 0) {
                    Some(at) => at as int + 1,
                    None => 0,
                },
            ),
            _ => Value::Missing,
        }
    }
}

/// `REPLACE`: "Java's dialect, with a leading `(?i)` as its `case`; a box where
/// the query does not write the pattern, or where the new text has a backslash."
/// "$1 is a group, a dot is no line break, null gives null."
pub open spec fn replace(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match (text_of(args[0]), text_of(args[2])) {
        (Value::Real(_), _) | (_, Value::Real(_)) => call_box(q, c, args),
        (Value::Str(s), Value::Str(new)) => match written_text(c, 1) {
            Some(written) => {
                let folds = starts(written, "(?i)"@);
                let pattern = if folds {
                    written.skip(4)
                } else {
                    written
                };
                let case = if folds {
                    Case::Ascii
                } else {
                    Case::Exact
                };
                let found = regex_matches(
                    Dialect::Java,
                    pattern,
                    Seq::empty(),
                    case,
                    Asks::Groups,
                    s,
                );
                if new.contains('\\') || found is None {
                    call_box(q, c, args)
                } else {
                    Value::Str(rewritten(s, found->0, new, 0, false))
                }
            },
            None => call_box(q, c, args),
        },
        _ => Value::Missing,
    }
}

/// The digest a name says: "md5, sha1, sha256 or sha512".
pub open spec fn algorithm(name: Text) -> Option<Algorithm> {
    let n = fold(Case::Ascii, name).filter(|c: char| c != '-');
    if n == "md5"@ {
        Some(Algorithm::Md5)
    } else if n == "sha1"@ {
        Some(Algorithm::Sha1)
    } else if n == "sha256"@ {
        Some(Algorithm::Sha256)
    } else if n == "sha512"@ {
        Some(Algorithm::Sha512)
    } else {
        None
    }
}

/// `HASH`: "where the query writes md5, sha1, sha256 or sha512; else a box."
pub open spec fn hashed(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written_text(c, 0) {
        Some(name) if algorithm(name) is Some => match text_of(args[1]) {
            Value::Real(_) => call_box(q, c, args),
            Value::Str(s) => Value::Str(hash(algorithm(name)->0, s)),
            _ => Value::Missing,
        },
        _ => call_box(q, c, args),
    }
}

/// One value of a flattened key as a text: "a number or a boolean as the event
/// writes it; null for an object", and "the text of a fraction" is a box.
pub open spec fn flattened_text(q: Asked, c: Call, v: Value) -> Value {
    match v {
        Value::Str(_) => v,
        Value::Int(n) => Value::Str(int_text(n)),
        Value::Bool(b) => Value::Str(
            if b {
                "true"@
            } else {
                "false"@
            },
        ),
        Value::Real(_) => call_box(q, c, seq![v]),
        _ => Value::Missing,
    }
}

/// `FIELD_EXTRACT`: "the key of a `flattened` field, as a column `field.key`
/// ..., where the query writes the key; else a box."
pub open spec fn field_extract(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let field = match written(c, 0) {
        Some(field) => column_name(field),
        None => None,
    };
    match (field, written_text(c, 1)) {
        (Some(name), Some(k)) => {
            let held = column(Value::Map(q.row), stored(q.cols, name) + "."@ + k);
            let each = listed(held).map_values(|v: Value| flattened_text(q, c, v)).filter(
                |v: Value| !(v is Missing),
            );
            if each.len() == 0 {
                Value::Missing
            } else if each.len() == 1 {
                each[0]
            } else {
                Value::List(each)
            }
        },
        _ => call_box(q, c, args),
    }
}

/// A unit of `DATE_DIFF` and how many of it make one of `DateUnit`, or how long
/// one is where it is shorter than a second (`DateDiff.Part` of 9.5.6).
pub open spec fn diff_count(unit: Text, a: int, b: int) -> Option<int> {
    let u = fold(Case::Ascii, unit);
    let whole = |of: DateUnit| date_diff(a, b, of, DateCount::Elapsed, "UTC"@);
    let short = |size: int| opentide_semantics::number::towards_zero(b - a, size);
    if u == "year"@ || u == "years"@ || u == "yyyy"@ || u == "yy"@ {
        Some(whole(DateUnit::Year))
    } else if u == "quarter"@ || u == "quarters"@ || u == "qq"@ || u == "q"@ {
        // "A quarter is three months."
        Some(opentide_semantics::number::towards_zero(whole(DateUnit::Month), 3))
    } else if u == "month"@ || u == "months"@ || u == "mm"@ || u == "m"@ {
        Some(whole(DateUnit::Month))
    } else if u == "week"@ || u == "weeks"@ || u == "wk"@ || u == "ww"@ {
        Some(whole(DateUnit::Week))
    } else if u == "day"@ || u == "days"@ || u == "dd"@ || u == "d"@ || u == "dayofyear"@ || u
        == "dy"@ || u == "y"@ || u == "weekday"@ || u == "weekdays"@ || u == "dw"@ {
        Some(whole(DateUnit::Day))
    } else if u == "hour"@ || u == "hours"@ || u == "hh"@ {
        Some(whole(DateUnit::Hour))
    } else if u == "minute"@ || u == "minutes"@ || u == "mi"@ || u == "n"@ {
        Some(whole(DateUnit::Minute))
    } else if u == "second"@ || u == "seconds"@ || u == "ss"@ || u == "s"@ {
        Some(whole(DateUnit::Second))
    } else if u == "millisecond"@ || u == "milliseconds"@ || u == "ms"@ {
        Some(short(1_000_000))
    } else if u == "microsecond"@ || u == "microseconds"@ || u == "mcs"@ {
        Some(short(1_000))
    } else if u == "nanosecond"@ || u == "nanoseconds"@ || u == "ns"@ {
        Some(short(1))
    } else {
        None
    }
}

/// `DATE_DIFF`: "whole units, cut toward zero ... Null where the count does not
/// fit 32 bits. A box where the query does not write the unit."
pub open spec fn date_difference(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written_text(c, 0) {
        Some(unit) => match (one(args[1]), one(args[2])) {
            (Value::Time(a), Value::Time(b)) => match diff_count(unit, a, b) {
                Some(n) => narrow(Ty::Int, Value::Int(n)),
                None => call_box(q, c, args),
            },
            _ => Value::Missing,
        },
        None => call_box(q, c, args),
    }
}

/// The part of a date that a `ChronoField`'s name says, among those a module
/// knows.
pub open spec fn known_part(name: Text) -> Option<DatePart> {
    let n = fold(Case::Ascii, name);
    if n == "year"@ {
        Some(DatePart::Year)
    } else if n == "month_of_year"@ {
        Some(DatePart::Month)
    } else if n == "day_of_month"@ {
        Some(DatePart::Day)
    } else if n == "hour_of_day"@ {
        Some(DatePart::Hour)
    } else if n == "minute_of_hour"@ {
        Some(DatePart::Minute)
    } else if n == "second_of_minute"@ {
        Some(DatePart::Second)
    } else if n == "day_of_week"@ {
        Some(DatePart::Weekday)
    } else if n == "day_of_year"@ {
        Some(DatePart::Yearday)
    } else {
        None
    }
}

/// `DATE_EXTRACT`: "where the query writes one of the parts it knows; else a
/// box." "day_of_week 1 is Monday."
pub open spec fn date_extract(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written_text(c, 0) {
        Some(name) if known_part(name) is Some => match one(args[1]) {
            Value::Time(at) => Value::Int(date_part(at, known_part(name)->0, "UTC"@)),
            _ => Value::Missing,
        },
        _ => call_box(q, c, args),
    }
}

/// How many of one character a text begins with.
pub open spec fn run(s: Text, c: char) -> nat
    decreases s.len(),
{
    if s.len() > 0 && s[0] == c {
        1 + run(s.skip(1), c)
    } else {
        0
    }
}

/// A Java date format of "the letters yyyy, MM, dd, HH, mm, ss and SSS", and of
/// marks that stand for themselves, as a module writes it; `None` for any other.
pub open spec fn module_format(f: Text) -> Option<Text>
    decreases f.len(),
    via module_format_ends
{
    if f.len() == 0 {
        Some(Seq::empty())
    } else {
        let c = f[0];
        let n = run(f, c);
        let letter = ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z');
        let made = if c == 'y' && n == 4 {
            Some("%Y"@)
        } else if c == 'M' && n == 2 {
            Some("%m"@)
        } else if c == 'd' && n == 2 {
            Some("%d"@)
        } else if c == 'H' && n == 2 {
            Some("%H"@)
        } else if c == 'm' && n == 2 {
            Some("%M"@)
        } else if c == 's' && n == 2 {
            Some("%S"@)
        } else if c == 'S' && n == 3 {
            Some("%3f"@)
        } else if letter || c == '\'' || c == '[' || c == ']' || c == '{' || c == '}' || c == '#' {
            None
        } else if c == '%' {
            Some(Seq::new(2 * n, |i: int| '%'))
        } else {
            Some(f.take(n as int))
        };
        match (made, module_format(f.skip(n as int))) {
            (Some(made), Some(rest)) => Some(made + rest),
            _ => None,
        }
    }
}

#[via_fn]
proof fn module_format_ends(f: Text) {
    if f.len() > 0 {
        assert(run(f, f[0]) >= 1);
        run_within(f, f[0]);
    }
}

/// A run is no longer than its text.
pub proof fn run_within(s: Text, c: char)
    ensures
        run(s, c) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] == c {
        run_within(s.skip(1), c);
    }
}

/// `DATE_FORMAT`: "where the query writes a format of the letters ..., or none;
/// else a box." "Without a format, 2024-03-06T10:17:36.123Z."
pub open spec fn date_format(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let format = if args.len() == 1 {
        Some("%Y-%m-%dT%H:%M:%S.%3fZ"@)
    } else {
        match written_text(c, 0) {
            Some(f) => module_format(f),
            None => None,
        }
    };
    match format {
        Some(format) => match converted(Ty::Time, one(args.last())) {
            Value::Time(at) => Value::Str(
                opentide_semantics::dated::format_time(format, "UTC"@, at),
            ),
            _ => Value::Missing,
        },
        None => call_box(q, c, args),
    }
}

/// Whether a format says the year.
pub open spec fn says_year(f: Text) -> bool {
    exists|i: int| 0 <= i && i + 4 <= f.len() && #[trigger] f.subrange(i, i + 4) == "yyyy"@
}

/// `DATE_PARSE`: "where the query writes a format of the letters above that has
/// the year; else a box." "Strict, null for any other text."
pub open spec fn date_parse(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written_text(c, 0) {
        Some(f) if args.len() == 2 && says_year(f) && module_format(f) is Some => match one(
            args[1],
        ) {
            Value::Str(s) => match opentide_semantics::dated::parse_time(
                module_format(f)->0,
                "UTC"@,
                s,
            ) {
                Some(at) => opentide_semantics::number::time(at),
                None => Value::Missing,
            },
            _ => Value::Missing,
        },
        _ => call_box(q, c, args),
    }
}

/// The first instant of a day of the calendar, in UTC.
pub open spec fn day_starts(year: int, month: int, day: int) -> int {
    day_number(year, month, day) * 86_400_000_000_000
}

/// Whether a span is one `bin` or a calendar's month and year give: "a box for
/// more months, for a quarter".
pub open spec fn truncates(span: Span) -> bool {
    match span {
        Span::Years(n) => n == 1,
        Span::Months(n) => n == 1,
        Span::Days(n) => n > 0,
        Span::Clock(n) => n > 0,
    }
}

/// A time cut to a span: the first instant of its month or year; else the
/// greatest whole number of spans, "7 days from a Monday", any other counted from
/// 1970-01-01. 1970-01-05 is a Monday.
pub open spec fn truncated(span: Span, at: int) -> Value {
    let c = opentide_semantics::text::civil("UTC"@, at);
    match span {
        Span::Years(_) => Value::Time(day_starts(c.year, 1, 1)),
        Span::Months(_) => Value::Time(day_starts(c.year, c.month, 1)),
        Span::Days(n) => bin(
            Value::Time(at),
            Value::Duration(n * 86_400_000_000_000),
            Value::Time(
                if n == 7 {
                    4int * 86_400_000_000_000
                } else {
                    0int
                },
            ),
        ),
        Span::Clock(n) => bin(Value::Time(at), Value::Duration(n), Value::Time(0)),
    }
}

/// A time and the span the query writes, or the box.
pub open spec fn trunc_or_box(
    q: Asked,
    c: Call,
    span: Option<Span>,
    v: Value,
    args: Seq<Value>,
) -> Value {
    match span {
        Some(span) if truncates(span) => match converted(Ty::Time, one(v)) {
            Value::Time(at) => truncated(span, at),
            _ => Value::Missing,
        },
        _ => call_box(q, c, args),
    }
}

/// `DATE_TRUNC(span, date)`.
pub open spec fn date_trunc(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let span = match written(c, 0) {
        Some(x) => span_of(x),
        None => None,
    };
    trunc_or_box(q, c, span, args[1], args)
}

/// A number as the double nearest to it, a fraction too.
pub open spec fn nearest_double(v: Value) -> Value {
    let (n, d) = fraction(v);
    real_value(n, d)
}

/// `BUCKET(n, w)` of two numbers: "`Floor(field / w) * w`, of doubles"
/// (`Bucket.java` builds `Mul(Floor(Div(field, w)), w)` with `w` a `double`
/// literal). So it is a `double` of whole numbers too, and the quotient is
/// rounded before its floor is taken: `BUCKET(n, 5)` of 7 is 5.0, of 12.0 by 0.1
/// is 12.0 and of 0.3 by 0.1 is 0.2; by `-5` it is the floor of a negative
/// quotient, and by 0 null (measured on 9.5.6). A zero has no sign here, where
/// the engine gives -0.0 for a negative product ("What this leaves out").
pub open spec fn bucket_of(v: Value, w: Value) -> Value {
    let width = nearest_double(w);
    match divide(nearest_double(v), width, Quotient::Real) {
        Value::Real(r) => {
            let (n, d) = fraction(Value::Real(r));
            arithmetic(Operation::Multiply, real_value(down(n, d), 1), width)
        },
        _ => Value::Missing,
    }
}

/// `BUCKET(field, width)`: `bin` of a time by the span the query writes, or of a
/// number by a number ([`bucket_of`]); "a box ... for a BUCKET that is given a
/// number of buckets".
pub open spec fn bucket(q: Asked, c: Call, t: Ty, args: Seq<Value>) -> Value {
    let span = match written(c, 1) {
        Some(x) => span_of(x),
        None => None,
    };
    if args.len() != 2 {
        call_box(q, c, args)
    } else if span is Some {
        trunc_or_box(q, c, span, args[0], args)
    } else {
        match (number(args[0]), number(args[1])) {
            (Some(v), Some(w)) if !(t is Time) => bucket_of(v, w),
            _ => if there(args[0]) && !(one(args[0]) is List) {
                call_box(q, c, args)
            } else {
                Value::Missing
            },
        }
    }
}

/// `TBUCKET(span, …)`: `bin` of `@timestamp`.
pub open spec fn tbucket(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let span = match written(c, 0) {
        Some(x) => span_of(x),
        None => None,
    };
    trunc_or_box(q, c, span, read(q, "@timestamp"@), args)
}

/// `DAY_NAME` and `MONTH_NAME`: "`format_time`, in English."
pub open spec fn named_of(format: Text, v: Value) -> Value {
    match one(v) {
        Value::Time(at) => Value::Str(opentide_semantics::dated::format_time(format, "UTC"@, at)),
        _ => Value::Missing,
    }
}

/// The values of a value that is there, none of one that is not.
pub open spec fn values_there(v: Value) -> Seq<Value> {
    if there(v) {
        listed(v)
    } else {
        Seq::empty()
    }
}

/// `MV_UNION`: "the different values of both, in the order they come first; a
/// null is no value, and null where neither has one" (the page: "Null values are
/// treated as empty sets; returns null only if both fields are null"). So the
/// values of one side are made different also where the other is null:
/// `MV_UNION(x, y)` over `x = [1, 1]` without `y` is 1, and `MV_UNION(null, [2,
/// 2, 1])` is `[2, 1]` (cases). One value left is that value.
pub open spec fn union_of(a: Value, b: Value) -> Value {
    if !there(a) && !there(b) {
        Value::Missing
    } else {
        held(Value::List(different(values_there(a) + values_there(b))))
    }
}

/// `MV_SORT`: "`list_sort`; a box for a descending order, for addresses and for
/// versions, and open where a field's type is not known."
pub open spec fn mv_sort(q: Asked, c: Call, t: Ty, id: Text, args: Seq<Value>) -> Value {
    let ascending = args.len() < 2 || (written_text(c, 1) matches Some(order) && fold(
        Case::Ascii,
        order,
    ) == "asc"@);
    if !there(args[0]) {
        Value::Missing
    } else if !ascending || t is Ip || t is Version || (t is Unknown && second(q.env, id)) {
        call_box(q, c, args)
    } else {
        match args[0] {
            Value::List(items) => held(
                Value::List(sorted(items, |a: Value, b: Value| keys(key(a), key(b)))),
            ),
            v => v,
        }
    }
}

/// `MV_SLICE`: "`slice` where the query writes a start and an end counted from
/// the same side; null when no value is there. Else a box." The end is included,
/// and without one the start is the end.
pub open spec fn mv_slice(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let start = written_whole(c, 1);
    let end = if args.len() < 3 {
        start
    } else {
        written_whole(c, 2)
    };
    match (start, end) {
        (Some(start), Some(end)) if (start >= 0) == (end >= 0) => if !there(args[0]) {
            Value::Missing
        } else {
            let items = listed(args[0]);
            let n = items.len() as int;
            let from = between_ends(
                if start < 0 {
                    n + start
                } else {
                    start
                },
                n,
            );
            let to = between_ends(
                if end < 0 {
                    n + end + 1
                } else {
                    end + 1
                },
                n,
            );
            if from >= to {
                Value::Missing
            } else if to - from == 1 {
                items[from]
            } else {
                Value::List(items.subrange(from, to))
            }
        },
        _ => call_box(q, c, args),
    }
}

/// The open value of the first argument of unknown type, from `i` on.
pub open spec fn first_unknown(types: Seq<Ty>, ids: Seq<Text>, i: nat) -> Option<Text>
    decreases types.len() - i,
{
    if i >= types.len() {
        None
    } else if types[i as int] is Unknown {
        Some(ids[i as int])
    } else {
        first_unknown(types, ids, i + 1)
    }
}

/// `GREATEST` and `LEAST` for the types of their arguments.
pub open spec fn greatest_or_least(
    q: Asked,
    c: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
) -> Value {
    let boxes = exists|i: int|
        0 <= i < types.len() && ((#[trigger] types[i]) is Ip || types[i] is Version);
    furthest(q, c, args, boxes, first_unknown(types, ids, 0), c.name@ == "greatest"@)
}

/// `TO_DATEPERIOD` and `TO_TIMEDURATION`: "the span the query writes; else a box."
pub open spec fn span_made(q: Asked, c: Call, args: Seq<Value>) -> Value {
    match written(c, 0) {
        Some(x) => match span_of(x) {
            Some(span) => span_value(span, written_words(x)),
            None => call_box(q, c, args),
        },
        None => call_box(q, c, args),
    }
}

/// A call of a function that is not about full text. It reads the values of the
/// arguments, their types and what the query writes, and of the row only the
/// columns that `TBUCKET` and `FIELD_EXTRACT` name by themselves. `types` are the
/// arguments', and `ids` the open values of the columns among them.
#[verifier::opaque]
pub open spec fn called(
    q: Asked,
    c: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
) -> Value {
    let name = c.name@;
    let t = if types.len() > 0 {
        types[0]
    } else {
        Ty::Unknown
    };
    if c.kind is Aggregate {
        // Aggregates are not said here.
        Value::Missing
    } else if (name == "mv_min"@ || name == "mv_max"@) && there(args[0]) && (t is Ip || t is Version
        || (t is Unknown && second(q.env, ids[0]))) {
        // The engine compares the bytes it keeps (`process` for `BytesRef` in
        // `MvMin.java`): addresses in the order of IPv6 and versions by their
        // parts, neither as texts. Where only the mapping says the type, which
        // order it is is open.
        call_box(q, c, args)
    } else if rounds(name) && (args.len() == 1 || (args.len() == 2 && name == "round"@)) {
        rounded(q, c, t, args)
    } else if name == "abs"@ || name == "mv_sum"@ {
        // Past the type of the argument there is none (`absExact` in `Abs.java`,
        // `addExact` in `MvSum.java`).
        narrow(t, of_row(q, "function"@, name, args))
    } else if name == "coalesce"@ || clamps(name) {
        // Each value is in the type of the call, as those of a `CASE` are.
        case_value(call_of(name, types), of_row(q, "function"@, name, args))
    } else if has_row(name) {
        if name == "cidr_match"@ && computes_network(c.args@) {
            call_box(q, c, args)
        } else {
            of_row(q, row_with(name, t).0, row_with(name, t).1, args)
        }
    } else if name == "log"@ {
        log(q, c, args)
    } else if name == "greatest"@ || name == "least"@ {
        greatest_or_least(q, c, args, types, ids)
    } else if name == "substring"@ {
        substring(q, c, args)
    } else if name == "locate"@ {
        locate(q, c, args)
    } else if name == "replace"@ {
        replace(q, c, args)
    } else if name == "hash"@ {
        hashed(q, c, args)
    } else if name == "field_extract"@ {
        field_extract(q, c, args)
    } else if name == "date_diff"@ {
        date_difference(q, c, taken_args(name, args))
    } else if name == "date_extract"@ {
        date_extract(q, c, taken_args(name, args))
    } else if name == "date_format"@ {
        date_format(q, c, args)
    } else if name == "date_parse"@ {
        date_parse(q, c, args)
    } else if name == "date_trunc"@ {
        date_trunc(q, c, args)
    } else if name == "bucket"@ {
        bucket(q, c, t, args)
    } else if name == "tbucket"@ {
        tbucket(q, c, args)
    } else if name == "day_name"@ {
        named_of("%A"@, taken_args(name, args)[0])
    } else if name == "month_name"@ {
        named_of("%B"@, taken_args(name, args)[0])
    } else if name == "mv_union"@ {
        union_of(args[0], args[1])
    } else if name == "mv_sort"@ {
        mv_sort(q, c, t, ids[0], args)
    } else if name == "mv_slice"@ {
        mv_slice(q, c, args)
    } else if name == "to_dateperiod"@ || name == "to_timeduration"@ {
        span_made(q, c, args)
    } else {
        call_box(q, c, args)
    }
}

/// The words of a span that has no fixed length.
pub open spec fn written_words(of: Expr) -> Text {
    match of.says {
        Says::Interval(n, u) => n@ + " "@ + u@,
        Says::Text(Some(s)) => s@,
        _ => Seq::empty(),
    }
}

// Full text --------------------------------------------------------------------------
/// The words of a text in lower case, as the standard analyzer cuts them.
pub open spec fn analyzed(s: Text) -> Seq<Text> {
    cut(s, words(Map::empty(), "unicode"@, s)).map_values(|w: Text| unicode_lower(w, false))
}

/// Whether a text writes a fraction of a second, and so one instant.
pub open spec fn has_fraction(s: Text) -> bool {
    s.contains('.') || s.contains(',')
}

/// One value of a field "equals the text (keyword, number, date), is in the
/// network (ip)". `asked` is what the query writes: a text, a number or a
/// boolean. A text without a fraction of a second stands for the whole second,
/// minute, hour or day beside a date, and digits for a millisecond of the epoch:
/// the engine is asked.
pub open spec fn equals_one(q: Asked, item: Value, asked: Value) -> bool {
    match item {
        Value::Ip(..) => in_network(item, asked) is True,
        Value::Time(_) => match asked {
            Value::Str(s) => if has_fraction(s) && dated(s) is Some {
                meet(q, Compare::Eq, item, beside_unknown(item, s)) is True
            } else {
                as_truth(boxed(q, "MATCH"@, seq![item, asked])) is True
            },
            _ => meet(q, Compare::Eq, item, asked) is True,
        },
        Value::Bool(_) => match asked {
            // The index takes the two words alone, and a search for any other
            // text is lenient: it finds nothing (`indexedValueForSearch` of
            // `BooleanFieldMapper.java`, `matchQueryOptions` of `Match.java`).
            Value::Str(s) => (s == "true"@ || s == "false"@) && meet(
                q,
                Compare::Eq,
                item,
                Value::Bool(s == "true"@),
            ) is True,
            _ => meet(q, Compare::Eq, item, asked) is True,
        },
        Value::Int(_) | Value::Real(_) => match asked {
            Value::Str(s) => read_number(s) matches Some(n) && meet(
                q,
                Compare::Eq,
                item,
                n,
            ) is True,
            _ => meet(q, Compare::Eq, item, asked) is True,
        },
        _ => meet(q, Compare::Eq, item, asked) is True,
    }
}

/// One value of a text field "has one of its words"; for a phrase, has them in a
/// row.
pub open spec fn has_words(q: Asked, item: Value, asked: Value, phrase: bool) -> bool {
    match (item, asked) {
        (Value::Str(s), Value::Str(v)) => {
            let (said, wanted) = (analyzed(s), analyzed(v));
            if phrase {
                wanted.len() > 0 && exists|i: int|
                    0 <= i <= said.len() - wanted.len() && #[trigger] said.subrange(
                        i,
                        i + wanted.len(),
                    ) == wanted
            } else {
                exists|i: int| 0 <= i < wanted.len() && said.contains(#[trigger] wanted[i])
            }
        },
        _ => equals_one(q, item, asked),
    }
}

/// `field : text`, `MATCH` and `MATCH_PHRASE`: "Any value of the field equals
/// the text (keyword, number, date), is in the network (ip), or has one of its
/// words (text); open between the first and the last where the mapping is not
/// known. False on a missing value." `raw` is the field's value, all of it.
pub open spec fn found(q: Asked, raw: Value, t: Ty, id: Text, asked: Value, phrase: bool) -> bool {
    let items = listed(raw);
    let cut_up = (t is Unknown || t is Text) && second(q.env, id);
    exists|i: int|
        0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && if t is Ip {
            in_network(items[i], asked) is True
        } else if cut_up {
            has_words(q, items[i], asked, phrase)
        } else {
            equals_one(q, items[i], asked)
        }
}

/// `field : text` for the two as the query writes them.
#[verifier::opaque]
pub open spec fn matched(q: Asked, field: Expr, asked: Value, phrase: bool) -> bool {
    let raw = match field.says {
        Says::Name(Some(n)) => column(Value::Map(q.row), stored(q.cols, n@)),
        Says::Cast(x, _) => match x.says {
            Says::Name(Some(n)) => column(Value::Map(q.row), stored(q.cols, n@)),
            _ => Value::Missing,
        },
        _ => Value::Missing,
    };
    found(q, raw, type_of(q.cols, field), mapping_id(q, field), asked, phrase)
}

/// `KQL("…")`: the clause the text holds, "as the profile of Kibana KQL says
/// Elasticsearch reads it".
pub open spec fn kql_holds(q: Asked, part: Part) -> bool {
    crate::kuery::meaning::holds(
        crate::kuery::meaning::Asked {
            env: q.env,
            own: q.own,
            reader: Reader::Elasticsearch,
            ecs: q.cols.ecs,
            now: q.now,
            row: q.row,
            of: Value::Map(q.row),
            path: None,
        },
        part,
    )
}

/// The full-text functions: "two-valued". "A box with options", and "where the
/// query does not write" the text of `KQL` or `QSTR`.
#[verifier::opaque]
pub open spec fn full_text(q: Asked, c: Call, args: Seq<Value>) -> Value {
    let name = c.name@;
    if name == "match"@ || name == "match_phrase"@ {
        match written(c, 0) {
            Some(field) if !has_options(c) && args.len() == 2 => Value::Bool(
                matched(q, field, args[1], name == "match_phrase"@),
            ),
            _ => call_box(q, c, args),
        }
    } else if name == "kql"@ {
        match written_text(c, 0) {
            Some(text) if !has_options(c) && kql_reading(text) is Some => Value::Bool(
                kql_holds(q, kql_reading(text)->0),
            ),
            _ => call_box(q, c, args),
        }
    } else {
        match written_text(c, 0) {
            Some(text) if !has_options(c) => Value::Bool(lucene_holds(q.env, q.row, text)),
            _ => call_box(q, c, args),
        }
    }
}

/// Whether a function asks about full text.
pub open spec fn is_full_text(name: Text) -> bool {
    name == "match"@ || name == "match_phrase"@ || name == "kql"@ || name == "qstr"@
}

// The expressions ----------------------------------------------------------------------
// `value` matches on what an expression says once, and each arm calls a function
// of its own with the values of the parts. The lists of those values are made by
// recursion on a count, as a loop makes them.
/// What an expression gives; `Missing` for null. A condition's value is its
/// truth.
pub open spec fn value(q: Asked, of: Expr) -> Value
    decreases of, 3nat, 0nat,
{
    match of.says {
        Says::Null | Says::Broken => Value::Missing,
        Says::Bool(b) => Value::Bool(b),
        Says::Number(s) => written_number(s@, false),
        Says::Text(Some(s)) => Value::Str(s@),
        Says::Text(None) | Says::Name(None) | Says::Parameter | Says::Deep => opaque(q, of),
        // `*` and a map of options are given to a box as they are written.
        Says::Star | Says::Options => Value::Str(source_at(q.text, of.at)),
        Says::Interval(..) => interval_value(of),
        Says::List(items) => list_value(items@, values_to(q, of, items@.len())),
        Says::Name(Some(n)) => read(q, n@),
        Says::Minus(x) => minus_value(q, *x, value(q, *x)),
        Says::Chain(_, rest) => chain_value(q, of, rest@.len()),
        Says::Cast(x, _) => cast_value(q, of, value(q, *x)),
        Says::Call(c) => if c.name@ == "case"@ {
            case_from(q, of, 0)
        } else {
            call_value(q, of, values_to(q, of, c.args@.len()))
        },
        Says::All(parts) => as_value(
            if lists_side(q, of) {
                listed_truth(q, of)
            } else {
                all_truth(q, facts(q, of), values_to(q, of, parts@.len()))
            },
        ),
        Says::Any(parts) => as_value(
            if lists_side(q, of) {
                listed_truth(q, of)
            } else {
                any(any_parts(q, of, parts@.len()))
            },
        ),
        Says::Not(x) => as_value(negation_truth(q, *x)),
        Says::Compare(op, left, right) => if (op is Eq || op is Ne) && (folds(q, *right, true)
            || folds(q, *right, false)) && one_test(q, *left) is Some {
            as_value(
                casing_truth(
                    q,
                    compared_with_bool(one_test(q, *left)->0, folds(q, *right, true), op is Ne),
                ),
            )
        } else if (op is Eq || op is Ne) && (folds(q, *left, true) || folds(q, *left, false))
            && one_test(q, *right) is Some {
            as_value(
                casing_truth(
                    q,
                    compared_with_bool(one_test(q, *right)->0, folds(q, *left, true), op is Ne),
                ),
            )
        } else {
            as_value(
                comparison(
                    q,
                    op,
                    *left,
                    *right,
                    value(q, *left),
                    value(q, *right),
                    uncased(q, *left),
                    uncased(q, *right),
                ),
            )
        },
        Says::In(x, is_not, values) => if values@.len() == 1 {
            // One value is `==`, and `NOT IN` of it `!=`.
            as_value(
                comparison(
                    q,
                    if is_not {
                        Compare::Ne
                    } else {
                        Compare::Eq
                    },
                    *x,
                    values@[0],
                    value(q, *x),
                    value(q, values@[0]),
                    uncased(q, *x),
                    uncased(q, values@[0]),
                ),
            )
        } else {
            as_value(
                negate_if(
                    is_not,
                    in_list(q, *x, values@, value(q, *x), values_to(q, of, values@.len())),
                ),
            )
        },
        Says::InQuery(x, is_not, pipeline) => as_value(
            negate_if(
                is_not,
                in_column(q, value(q, *x), one_column(q.env, q.now, q.events, *pipeline)),
            ),
        ),
        Says::InTuples(operands, is_not) => as_value(
            tuples_truth(q, is_not, values_to(q, of, operands@.len())),
        ),
        // "`present`": a list of several has a value.
        Says::IsNull(x, is_not) => Value::Bool(there(value(q, *x)) == is_not),
        Says::Like(like) => as_value(
            if patterns_read(like) {
                like_truth(q, like, value(q, *like.of), uncased(q, *like.of), like.is_not)
            } else {
                as_truth(opaque(q, of))
            },
        ),
        Says::Match(field, asked) => Value::Bool(matched(q, *field, value(q, *asked), false)),
    }
}

/// The value of the part at `i` of the parts that an expression lists: the items
/// of a list, the parts of `AND` and `OR`, the arguments of a call, the values of
/// `IN`, and what stands before an `IN` of tuples.
pub open spec fn value_at(q: Asked, of: Expr, i: int) -> Value
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::List(items) => if 0 <= i < items@.len() {
            value(q, items@[i].1)
        } else {
            Value::Missing
        },
        Says::All(parts) => if 0 <= i < parts@.len() {
            if lone_in(parts@[i]) {
                as_value(open_in(q, parts@[i]))
            } else {
                value(q, parts@[i])
            }
        } else {
            Value::Missing
        },
        Says::Any(parts) => if 0 <= i < parts@.len() {
            if lone_in(parts@[i]) {
                as_value(open_in(q, parts@[i]))
            } else {
                value(q, parts@[i])
            }
        } else {
            Value::Missing
        },
        Says::Call(c) => if 0 <= i < c.args@.len() {
            value(q, c.args@[i])
        } else {
            Value::Missing
        },
        Says::In(_, _, values) => if 0 <= i < values@.len() {
            value(q, values@[i])
        } else {
            Value::Missing
        },
        Says::InTuples(operands, _) => if 0 <= i < operands@.len() {
            value(q, operands@[i])
        } else {
            Value::Missing
        },
        _ => Value::Missing,
    }
}

/// Whether a side of an `AND` or `OR` is a value that holds a list.
#[verifier::opaque]
pub open spec fn lists_side(q: Asked, of: Expr) -> bool
    decreases of, 2nat, 0nat,
{
    some_list(values_to(q, of, sides(of)))
}

/// How many sides an `AND` or `OR` has.
pub open spec fn sides(of: Expr) -> nat {
    match of.says {
        Says::All(parts) => parts@.len(),
        Says::Any(parts) => parts@.len(),
        _ => 0,
    }
}

/// Whether one of some values is a list.
pub open spec fn some_list(vs: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]) is List
}

/// An `AND` or `OR` with a side that holds a list ([`folded`]). A constant that decides it
/// does before a row is read, as does a contradiction: `b OR true` is `true` and `n == 1 AND
/// n == 2 AND b` `false` (measured).
#[verifier::opaque]
pub open spec fn listed_truth(q: Asked, of: Expr) -> Truth
    decreases of, 2nat, 1nat,
{
    match of.says {
        Says::All(parts) => if contradicted(q, facts(q, of)) || exists|i: int|
            0 <= i < parts@.len() && simplified(q, #[trigger] parts@[i], false) {
            Truth::False
        } else {
            folded(
                true,
                values_to(q, of, parts@.len()).map_values(|v: Value| as_truth(v)),
                held_lists(values_to(q, of, parts@.len())),
                constant_sides(q, of, parts@.len()),
                parts@.len(),
            )
        },
        Says::Any(parts) => if exists|i: int|
            0 <= i < parts@.len() && simplified(q, #[trigger] parts@[i], true) {
            Truth::True
        } else {
            folded(
                false,
                any_parts(q, of, parts@.len()),
                held_lists(values_to(q, of, parts@.len())),
                constant_sides(q, of, parts@.len()),
                parts@.len(),
            )
        },
        _ => Truth::Unknown,
    }
}

/// Which of the first `n` sides are the constant that an `AND` or `OR` drops: `true` of an
/// `AND` and `false` of an `OR`.
pub open spec fn constant_sides(q: Asked, of: Expr, n: nat) -> Seq<bool>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        constant_sides(q, of, (n - 1) as nat).push(
            match of.says {
                Says::All(parts) => n <= parts@.len() && simplified(q, parts@[n - 1], true),
                Says::Any(parts) => n <= parts@.len() && simplified(q, parts@[n - 1], false),
                _ => false,
            },
        )
    }
}

/// The values of the first `n` parts.
pub open spec fn values_to(q: Asked, of: Expr, n: nat) -> Seq<Value>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        values_to(q, of, (n - 1) as nat).push(value_at(q, of, n - 1))
    }
}

/// Whether a condition holds, fails or is unknown: "a condition that is null or a
/// list is not" true.
pub open spec fn holds(q: Asked, of: Expr) -> Truth {
    as_truth(value(q, of))
}

/// The value of what `TO_LOWER` and `TO_UPPER` are of, however many of them
/// there are.
pub open spec fn uncased(q: Asked, of: Expr) -> Value
    decreases of, 4nat, 0nat,
{
    match of.says {
        Says::Call(c) => if is_casing(of) {
            uncased(q, c.args@[0])
        } else {
            value(q, of)
        },
        _ => value(q, of),
    }
}

/// A span literal.
pub open spec fn interval_value(of: Expr) -> Value {
    match span_literal(of) {
        Some(span) => span_value(span, written_words(of)),
        None => Value::Missing,
    }
}

/// `[a, -b]`: `each` are the values of the items without their signs.
pub open spec fn list_value(items: Seq<(bool, Expr)>, each: Seq<Value>) -> Value {
    Value::List(
        Seq::new(
            items.len(),
            |i: int|
                if items[i].0 {
                    match items[i].1.says {
                        Says::Number(s) => written_number(s@, true),
                        _ => Value::Missing,
                    }
                } else {
                    each[i]
                },
        ),
    )
}

/// `-x`, `v` the value of `x`: a number with its sign, or the negation.
pub open spec fn minus_value(q: Asked, x: Expr, v: Value) -> Value {
    match x.says {
        Says::Number(s) => written_number(s@, true),
        _ => negated(q, type_of(q.cols, x), v),
    }
}

/// `x::type`, `v` the value of `x`: "the conversion function of the type".
pub open spec fn cast_value(q: Asked, of: Expr, v: Value) -> Value {
    match of.says {
        Says::Cast(x, t) => cast_of(q, of, t@, type_of(q.cols, *x), v),
        _ => Value::Missing,
    }
}

/// The same for the type of `x`, which over aggregates is not that of a column.
pub open spec fn cast_of(q: Asked, of: Expr, t: Text, from: Ty, v: Value) -> Value {
    let function = cast_function(t);
    if has_row(function) {
        held(by_row_with(q.env, q.own, q.now, function, from, seq![v]))
    } else if function == "to_dateperiod"@ || function == "to_timeduration"@ {
        match of.says {
            Says::Cast(x, _) if span_of(of) is Some => span_value(
                span_of(of)->0,
                written_words(*x),
            ),
            _ => boxed(q, upper(function), seq![v]),
        }
    } else {
        boxed(q, upper(function), seq![v])
    }
}

/// A call that is not `CASE`, for the values of its arguments.
pub open spec fn call_value(q: Asked, of: Expr, args: Seq<Value>) -> Value {
    match of.says {
        Says::Call(c) => if c.name@.len() > 0 && c.name@[0] == '?' {
            // The name of the function is a parameter.
            opaque(q, of)
        } else if is_full_text(c.name@) {
            full_text(q, c, args)
        } else {
            called(q, c, args, argument_types(q, c), argument_ids(q, c))
        },
        _ => Value::Missing,
    }
}

/// The types of a call's arguments.
pub open spec fn argument_types(q: Asked, c: Call) -> Seq<Ty> {
    Seq::new(
        c.args@.len(),
        |i: int|
            match written(c, i) {
                Some(x) => type_of(q.cols, x),
                None => Ty::Other,
            },
    )
}

/// The open value of the mapping for each argument of a call.
pub open spec fn argument_ids(q: Asked, c: Call) -> Seq<Text> {
    Seq::new(
        c.args@.len(),
        |i: int|
            match written(c, i) {
                Some(x) => mapping_id(q, x),
                None => "esql:mapping"@,
            },
    )
}

/// A chain's value after its first `n` steps, from the left.
pub open spec fn chain_value(q: Asked, of: Expr, n: nat) -> Value
    decreases of, 1nat, n,
{
    match of.says {
        Says::Chain(first, rest) => if n == 0 || n > rest@.len() {
            value(q, *first)
        } else {
            let before = (n - 1) as nat;
            let (sign, next) = (rest@[n - 1].0, rest@[n - 1].1);
            unsigned_floor(
                unsigned_after(*first, rest@, n),
                operate(
                    q,
                    sign,
                    chain_value(q, of, before),
                    chain_type(q.cols, of, before),
                    if before == 0 {
                        operand_name(q.cols, *first)
                    } else {
                        "?"@
                    },
                    value(q, next),
                    type_of(q.cols, next),
                    operand_name(q.cols, next),
                ),
            )
        },
        _ => Value::Missing,
    }
}

/// `CASE` from the argument at `i` on: "the value of the first condition that is
/// true ... The last argument alone is the `else`." The value is in the type of
/// the `CASE` ([`case_value`]).
pub open spec fn case_from(q: Asked, of: Expr, i: nat) -> Value
    decreases
            of,
            1nat,
            (match of.says {
                Says::Call(c) => c.args@.len() - i,
                _ => 0int,
            }),
{
    match of.says {
        Says::Call(c) => if i >= c.args@.len() {
            Value::Missing
        } else if i == c.args@.len() - 1 {
            case_value(type_of(q.cols, of), value(q, c.args@[i as int]))
        } else if as_truth(value(q, c.args@[i as int])) is True {
            case_value(type_of(q.cols, of), value(q, c.args@[i as int + 1]))
        } else {
            case_from(q, of, i + 2)
        },
        _ => Value::Missing,
    }
}

/// A value of `CASE` whose type is `ty`, the type of its first value that is not
/// null ([`call_of`]). "If the inputs ... are mixed numeric types, cast the rest
/// of the numeric field or value to the first numeric data type if applicable,
/// the same applies to Case" (`ImplicitCasting` of `Analyzer.java`): under a
/// `double` a whole number is the double nearest to it, each one of a list
/// (`ToDouble`). Under a `long` an `integer` is the same number. Elasticsearch
/// refuses a later value of a wider type, and any two other types that differ
/// (`resolveValueType` of `Case.java`; `keyword` and `text` are one). Measured on
/// 9.5.6: `CASE(c, 1.5, 1)` is 1.0 where `c` is false, and its text "1.0";
/// `CASE(c, 1.5, n)` of 9007199254740993 is 9007199254740992.0 and of `[1, 2]`
/// `[1.0, 2.0]`; `CASE(c, 2147483648, 1)` is 1; `CASE(c, 1, 2147483648)` and
/// `CASE(c, 1, 2.5)` are refused. So are the values of `COALESCE`: `COALESCE(d, n)` of
/// a null `double` `d` is 1.0 for 1 and `[1.0, 2.0]` for `[1, 2]`, `COALESCE(null, d, 5)`
/// is 5.0, and `COALESCE(n, 2.5)` of an `integer` `n` is refused.
pub open spec fn case_value(ty: Ty, v: Value) -> Value {
    if ty is Double {
        match v {
            Value::List(items) => Value::List(items.map_values(|x: Value| as_double(x))),
            _ => as_double(v),
        }
    } else {
        v
    }
}

/// A whole number as the double nearest to it, and any other value as it is.
pub open spec fn as_double(v: Value) -> Value {
    match v {
        Value::Int(n) => opentide_semantics::number::real_value(n, 1),
        _ => v,
    }
}

/// `AND`: `said` is what its parts say of its columns, and `each` their values.
pub open spec fn all_truth(q: Asked, said: Seq<Fact>, each: Seq<Value>) -> Truth {
    if contradicted(q, said) {
        // "What the engine works out before it reads a row is not unknown:
        // `n == 1 AND n == 2` is false where n is missing."
        Truth::False
    } else {
        all(each.map_values(|v: Value| as_truth(v)))
    }
}

/// What an `AND` or an `OR` of two sides is, of which neither holds a list.
pub open spec fn both_of(and: bool, a: Truth, b: Truth) -> Truth {
    if and {
        all(seq![a, b])
    } else {
        any(seq![a, b])
    }
}

/// Which values are lists.
pub open spec fn held_lists(vs: Seq<Value>) -> Seq<bool> {
    vs.map_values(|v: Value| v is List)
}

/// What the first `n` sides of an `AND` or an `OR` come to, and whether that is the value of
/// one side that holds a list: `ts` what each says, `lists` whether its value is a list and
/// `gone` whether the engine drops it before a row is read. Nothing where each is gone.
pub open spec fn folded_to(
    and: bool,
    ts: Seq<Truth>,
    lists: Seq<bool>,
    gone: Seq<bool>,
    n: nat,
) -> Option<(Truth, bool)>
    decreases n,
{
    if n == 0 {
        None
    } else {
        let before = folded_to(and, ts, lists, gone, (n - 1) as nat);
        if gone[n - 1] {
            before
        } else {
            match before {
                None => Some((ts[n - 1], lists[n - 1])),
                Some((t, list)) => if list || lists[n - 1] {
                    Some((Truth::Unknown, false))
                } else {
                    Some((both_of(and, t, ts[n - 1]), false))
                },
            }
        }
    }
}

/// An `AND` or an `OR` where a side may hold a list. The engine works two sides out at a
/// time, from the left, and gives null where a side is a list, whatever the other is
/// (`EvaluatorMapper` of a block of several values). Measured on 9.5.6, of `b` = `[true,
/// false]` and `n` = 1: `b OR n == 1` is null, `b OR n == 1 OR s == "x"` is `true` where `s`
/// is `"x"`, `n == 1 OR s == "x" OR b` is null.
pub open spec fn folded(
    and: bool,
    ts: Seq<Truth>,
    lists: Seq<bool>,
    gone: Seq<bool>,
    n: nat,
) -> Truth {
    match folded_to(and, ts, lists, gone, n) {
        Some((t, _)) => t,
        None => said(and),
    }
}

/// What the part at `i` of an `OR` is to it.
pub open spec fn any_part(q: Asked, of: Expr, i: int) -> Truth
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::Any(parts) => if 0 <= i < parts@.len() {
            if one_of_several(parts@, i) || one_of_several_others(q, parts@, i) {
                computed_equals(q, parts@[i])
            } else {
                part_truth(q, parts@[i])
            }
        } else {
            Truth::Unknown
        },
        _ => Truth::Unknown,
    }
}

/// What the first `n` parts of an `OR` are to it.
pub open spec fn any_parts(q: Asked, of: Expr, n: nat) -> Seq<Truth>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        any_parts(q, of, (n - 1) as nat).push(any_part(q, of, n - 1))
    }
}

/// `NOT x`. Where `x` comes down to one test of a casing, the rules before that
/// of the casing run first ([`one_test`]), so `NOT NOT TO_LOWER(s) == "A"` keeps
/// no row, with `s` or without, and `NOT (TO_LOWER(s) == "A" AND 1 == 1)` those
/// with `s`. `NOT` of `==` is `!=` and the other way round.
pub open spec fn negation_truth(q: Asked, x: Expr) -> Truth
    decreases x, 6nat, 0nat,
{
    if lone_in(x) {
        not(open_in(q, x))
    } else if one_test(q, x) is Some {
        casing_truth(q, under_not(one_test(q, x)->0))
    } else {
        match x.says {
            Says::Not(y) => part_truth(q, *y),
            Says::Compare(Compare::Eq, left, right) => comparison(
                q,
                Compare::Ne,
                *left,
                *right,
                value(q, *left),
                value(q, *right),
                uncased(q, *left),
                uncased(q, *right),
            ),
            Says::Compare(Compare::Ne, left, right) => comparison(
                q,
                Compare::Eq,
                *left,
                *right,
                value(q, *left),
                value(q, *right),
                uncased(q, *left),
                uncased(q, *right),
            ),
            Says::In(y, is_not, values) => if values@.len() == 1 {
                comparison(
                    q,
                    if is_not {
                        Compare::Eq
                    } else {
                        Compare::Ne
                    },
                    *y,
                    values@[0],
                    value(q, *y),
                    value(q, values@[0]),
                    uncased(q, *y),
                    uncased(q, values@[0]),
                )
            } else {
                not(as_truth(value(q, x)))
            },
            Says::Like(like) => if patterns_read(like) {
                like_truth(q, like, value(q, *like.of), uncased(q, *like.of), !like.is_not)
            } else {
                not(as_truth(value(q, x)))
            },
            _ => not(as_truth(value(q, x))),
        }
    }
}

/// `IN` of tuples: the plain tree has what stands before the `IN` only, and the
/// engine is asked of it.
pub open spec fn tuples_truth(q: Asked, is_not: bool, operands: Seq<Value>) -> Truth {
    negate_if(is_not, as_truth(boxed(q, "IN"@, operands)))
}

/// A part of an `OR` that is one value of an `IN`: the two are compared as they
/// are, the casing computed.
#[verifier::opaque]
pub open spec fn computed_equals(q: Asked, of: Expr) -> Truth
    decreases of, 2nat, 0nat,
{
    match of.says {
        Says::Compare(_, left, right) => compared(
            q,
            Compare::Eq,
            value(q, *left),
            type_of(q.cols, *left),
            text_literal(*left),
            value(q, *right),
            type_of(q.cols, *right),
            text_literal(*right),
            mapping_id(q, *left),
        ),
        Says::In(x, _, values) => if values@.len() == 1 {
            compared(
                q,
                Compare::Eq,
                value(q, *x),
                type_of(q.cols, *x),
                text_literal(*x),
                value(q, values@[0]),
                type_of(q.cols, values@[0]),
                text_literal(values@[0]),
                mapping_id(q, *x),
            )
        } else {
            Truth::Unknown
        },
        Says::Like(like) => compared(
            q,
            Compare::Eq,
            value(q, *like.of),
            type_of(q.cols, *like.of),
            None,
            Value::Str(only_text(pattern_texts(like)[0], like.is_regex)->0),
            Ty::Text,
            Some(only_text(pattern_texts(like)[0], like.is_regex)->0),
            mapping_id(q, *like.of),
        ),
        _ => Truth::Unknown,
    }
}

/// What a `LIKE` or `RLIKE` says of its column where one text alone matches it: `==`.
/// The engine makes none of `LIKE ""`, but does of `RLIKE ""`.
pub open spec fn like_facts(q: Asked, like: Like) -> Seq<Fact> {
    let said = one_text(pattern_texts(like), like.is_regex);
    if patterns_read(like) && subject(*like.of) is Some && said is Some && (like.is_regex
        || said->0.len() > 0) {
        fact(q, *like.of, Compare::Eq, Value::Str(said->0))
    } else {
        Seq::empty()
    }
}

/// What the conjuncts of a chain of `AND` say of its columns.
pub open spec fn facts(q: Asked, of: Expr) -> Seq<Fact>
    decreases of, 2nat, 0nat,
{
    match of.says {
        Says::All(parts) => facts_to(q, of, parts@.len()),
        Says::Compare(op, left, right) => if subject(*left) is Some && row_free(*right) {
            fact(q, *left, op, value(q, *right))
        } else if subject(*right) is Some && row_free(*left) {
            fact(q, *right, turned(op), value(q, *left))
        } else if op is Eq && folds(q, *right, true) {
            // The condition stands for itself (`BooleanFunctionEqualsElimination.java`).
            facts(q, *left)
        } else if op is Eq && folds(q, *left, true) {
            facts(q, *right)
        } else {
            Seq::empty()
        },
        // `NOT NOT y` is `y`, and `y OR false` is `y`, before the engine looks
        // for contradictions.
        Says::Not(x) => match x.says {
            Says::Not(y) => facts(q, *y),
            // `NOT` of a `NOT IN` and of a `NOT LIKE` are the `IN` and the `LIKE`.
            Says::In(y, is_not, values) => if is_not && values@.len() == 1 && subject(*y) is Some
                && row_free(values@[0]) {
                fact(q, *y, Compare::Eq, value(q, values@[0]))
            } else {
                Seq::empty()
            },
            Says::Like(like) => if like.is_not {
                like_facts(q, like)
            } else {
                Seq::empty()
            },
            _ => Seq::empty(),
        },
        Says::Any(parts) => if parts@.len() == 2 && folds(q, parts@[1], false) {
            facts(q, parts@[0])
        } else if parts@.len() == 2 && folds(q, parts@[0], false) {
            facts(q, parts@[1])
        } else {
            Seq::empty()
        },
        // One value of `IN`, and a pattern that is one text, are `==`.
        Says::In(x, is_not, values) => if !is_not && values@.len() == 1 && subject(*x) is Some
            && row_free(values@[0]) {
            fact(q, *x, Compare::Eq, value(q, values@[0]))
        } else {
            Seq::empty()
        },
        Says::Like(like) => if !like.is_not {
            like_facts(q, like)
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// What the first `n` parts of an `AND` say.
pub open spec fn facts_to(q: Asked, of: Expr, n: nat) -> Seq<Fact>
    decreases of, 1nat, n,
{
    match of.says {
        Says::All(parts) => if n == 0 || n > parts@.len() {
            Seq::empty()
        } else {
            facts_to(q, of, (n - 1) as nat) + facts(q, parts@[n - 1])
        },
        _ => Seq::empty(),
    }
}

/// `left op right` for the two as the query writes them, `a` and `b` their
/// values, `xa` and `xb` what they are the casing of. `!=` is `not` of `==`.
#[verifier::opaque]
pub open spec fn comparison(
    q: Asked,
    op: Compare,
    left: Expr,
    right: Expr,
    a: Value,
    b: Value,
    xa: Value,
    xb: Value,
) -> Truth {
    let equality = op is Eq || op is Ne;
    if equality && is_casing(left) && row_free(right) && b is Str {
        cased_equals(q, left, xa, b->Str_0, op is Ne)
    } else if equality && is_casing(right) && row_free(left) && a is Str {
        // A constant on the left is read as if on the right.
        cased_equals(q, right, xb, a->Str_0, op is Ne)
    } else {
        negate_if(
            op is Ne,
            compared(
                q,
                op,
                a,
                type_of(q.cols, left),
                text_literal(left),
                b,
                type_of(q.cols, right),
                text_literal(right),
                order_id(q, left, right),
            ),
        )
    }
}

// What is worked out before a row is read ----------------------------------------------
/// Whether an expression reads nothing of the row.
pub open spec fn row_free(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Null | Says::Bool(_) | Says::Number(_) | Says::Text(_) | Says::Interval(..) => true,
        Says::List(items) => forall|i: int|
            0 <= i < items@.len() ==> row_free((#[trigger] items@[i]).1),
        Says::Minus(x) => row_free(*x),
        Says::Cast(x, _) => row_free(*x),
        Says::Chain(first, rest) => row_free(*first) && forall|i: int|
            0 <= i < rest@.len() ==> row_free((#[trigger] rest@[i]).1),
        Says::Call(c) => !is_full_text(c.name@) && !(c.kind is Aggregate) && forall|i: int|
            0 <= i < c.args@.len() ==> row_free(#[trigger] c.args@[i]),
        // A condition of constants is a constant too, so `NOT (null AND 1 == 2)`
        // keeps every row and `NOT (null OR 1 == 2)` none.
        Says::Compare(_, left, right) => row_free(*left) && row_free(*right),
        Says::In(x, _, values) => row_free(*x) && forall|i: int|
            0 <= i < values@.len() ==> row_free(#[trigger] values@[i]),
        Says::IsNull(x, _) => row_free(*x),
        Says::Like(like) => row_free(*like.of) && forall|i: int|
            0 <= i < like.patterns@.len() ==> row_free(#[trigger] like.patterns@[i]),
        Says::Not(x) => row_free(*x),
        Says::All(parts) => forall|i: int| 0 <= i < parts@.len() ==> row_free(#[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int| 0 <= i < parts@.len() ==> row_free(#[trigger] parts@[i]),
        _ => false,
    }
}

/// What a fact is of: a column, or the casing of one.
pub open spec fn subject(of: Expr) -> Option<(Seq<Text>, Text)> {
    match column_name(of) {
        Some(name) => Some((Seq::empty(), name)),
        None => cased_column(of),
    }
}

/// What a conjunct says of a column: that it stands so to a constant.
pub ghost struct Fact {
    /// The column, as the query names it, after its casing functions.
    pub name: (Seq<Text>, Text),
    /// How it stands.
    pub op: Compare,
    /// The constant, converted to the column's type.
    pub constant: Value,
}

/// The column an expression is, where it is one.
pub open spec fn column_name(of: Expr) -> Option<Text> {
    match of.says {
        Says::Name(Some(n)) => Some(n@),
        _ => None,
    }
}

/// The fact a column or its casing, an operator and a constant make; none for a `date`, whose
/// equalities the engine does not fold.
pub open spec fn fact(q: Asked, column: Expr, op: Compare, constant: Value) -> Seq<Fact> {
    let t = type_of(q.cols, column);
    if op is Ne || t is Time {
        Seq::empty()
    } else {
        seq![Fact { name: subject(column)->0, op, constant: converted(t, constant) }]
    }
}

/// Whether two texts can both stand as `op` says for one type that the mapping
/// may give a column: as two addresses (`"::1"` and `"0::1"` are one), as two
/// words of a boolean, or as two instants.
pub open spec fn one_in_a_type(q: Asked, op: Compare, a: Text, b: Text) -> bool {
    let (x, y) = (fold(Case::Ascii, a), fold(Case::Ascii, b));
    ||| addressed(a) is Some && addressed(b) is Some && meet(
        q,
        op,
        addressed(a)->0,
        addressed(b)->0,
    ) is True
    ||| op is Eq && x == y && (x == "true"@ || x == "false"@)
    ||| dated(a) is Some && dated(b) is Some && meet(
        q,
        op,
        Value::Time(millis(dated(a)->0)),
        Value::Time(millis(dated(b)->0)),
    ) is True
}

/// What `c op d` is for two constants of the column `name`, as the engine
/// compares them for the column's type (`BinaryComparison.compare` in
/// `PropagateEquals.java`); `False` is a contradiction. A casing is a text. Where
/// only the mapping says the type, two texts contradict each other only where no
/// type lets both stand, and the order of two that could be versions is open.
pub open spec fn both_stand(
    q: Asked,
    name: (Seq<Text>, Text),
    op: Compare,
    c: Value,
    d: Value,
) -> Truth {
    let t = if name.0.len() > 0 {
        Ty::Text
    } else {
        column_type(q.cols, name.1)
    };
    let ordered = !(op is Eq || op is Ne);
    if ordered && t is Version {
        as_truth(boxed(q, sign_of(op), seq![c, d]))
    } else {
        match (c, d) {
            (Value::Str(a), Value::Str(b)) if t is Unknown => if one_in_a_type(q, op, a, b) {
                Truth::True
            } else if ordered && (version_ordered(a) || version_ordered(b)) && second(
                q.env,
                "esql:mapping:"@ + stored(q.cols, name.1),
            ) {
                as_truth(boxed(q, sign_of(op), seq![c, d]))
            } else {
                meet(q, op, c, d)
            },
            _ => meet(q, op, c, d),
        }
    }
}

/// Whether two facts cannot both hold: `x == c` beside `x op d` where `c op d`
/// is false for the column's type ([`both_stand`]).
#[verifier::opaque]
pub open spec fn contradicted(q: Asked, facts: Seq<Fact>) -> bool {
    exists|i: int, j: int|
        0 <= i < facts.len() && 0 <= j < facts.len() && (#[trigger] facts[i]).op is Eq
            && facts[i].name == (#[trigger] facts[j]).name && both_stand(
            q,
            facts[i].name,
            facts[j].op,
            facts[i].constant,
            facts[j].constant,
        ) is False
}

// `WHERE` ------------------------------------------------------------------------------
/// Whether a condition is worked out to `to` before any row is read: it reads
/// nothing and gives it (`ConstantFolding.java`), a part decides it (`false` an
/// `AND`, `true` an `OR`: `BooleanSimplification.java`), or what an `AND` says of
/// its columns cannot be (`PropagateEquals.java`). Those rules run before the
/// one that drops a null part (`LogicalPlanOptimizer.java`, `operators()`), so
/// `NOT (null AND false)` keeps every row.
pub open spec fn decided(q: Asked, of: Expr, to: bool) -> bool
    decreases of,
{
    (row_free(of) && holds(q, of) == said(to)) || match of.says {
        Says::Not(x) => decided(q, *x, !to),
        Says::All(parts) => if to {
            forall|i: int| 0 <= i < parts@.len() ==> decided(q, #[trigger] parts@[i], true)
        } else {
            contradicted(q, facts(q, of)) || exists|i: int|
                0 <= i < parts@.len() && decided(q, #[trigger] parts@[i], false)
        },
        Says::Any(parts) => if to {
            exists|i: int| 0 <= i < parts@.len() && decided(q, #[trigger] parts@[i], true)
        } else {
            forall|i: int| 0 <= i < parts@.len() ==> decided(q, #[trigger] parts@[i], false)
        },
        _ => false,
    }
}

/// Whether a condition is null before any row is read: its type is `null`
/// (`isGuaranteedNull` of `Expressions.java`: a literal, or a column an `EVAL`
/// gave a null), it reads nothing and gives null, a null stands where it makes
/// the whole null (`FoldNull.java`), an `AND` that is not decided has a part
/// that is null, or an `OR` has such parts and others that are false
/// (`foldBinaryLogic` of `PruneFilters.java`).
pub open spec fn null_for_all(q: Asked, of: Expr) -> bool
    decreases of,
{
    type_of(q.cols, of) is Null || (row_free(of) && value(q, of) is Missing) || match of.says {
        Says::Minus(x) => null_for_all(q, *x),
        Says::Cast(x, _) => null_for_all(q, *x),
        Says::Not(x) => null_for_all(q, *x),
        Says::Like(like) => null_for_all(q, *like.of),
        Says::In(x, _, _) => null_for_all(q, *x),
        Says::Compare(_, left, right) => null_for_all(q, *left) || null_for_all(q, *right),
        Says::Chain(first, rest) => null_for_all(q, *first) || exists|i: int|
            0 <= i < rest@.len() && null_for_all(q, (#[trigger] rest@[i]).1),
        Says::All(parts) => !decided(q, of, false) && exists|i: int|
            0 <= i < parts@.len() && null_for_all(q, #[trigger] parts@[i]),
        Says::Any(parts) => (exists|i: int|
            0 <= i < parts@.len() && null_for_all(q, #[trigger] parts@[i])) && forall|i: int|
            0 <= i < parts@.len() ==> null_for_all(q, #[trigger] parts@[i]) || decided(
                q,
                parts@[i],
                false,
            ),
        _ => false,
    }
}

/// Whether Elasticsearch may have a null for `x IN (FROM …)` before it reads a row. It runs the
/// query first and writes its values where the query stood. Of values that are all null, or
/// lists, which equal nothing, it makes a null. Where `x` is written, it works the `IN` out:
/// a null too, where one of them is null and `x` is none of them.
pub open spec fn null_found(q: Asked, x: Expr, values: Seq<Value>) -> bool {
    let none = |v: Value| one(v) is Missing || one(v) is List;
    if column_name(x) is Some {
        values.len() > 0 && forall|i: int| 0 <= i < values.len() ==> none(#[trigger] values[i])
    } else {
        exists|i: int| 0 <= i < values.len() && none(#[trigger] values[i])
    }
}

/// Whether such a null may stand in an `AND` or `OR` under a `NOT`, where it decides of the
/// rows: "`null AND x` is null whatever x is" and "`null OR x` is x", as [`filtered`] says of
/// a null that the query writes. `NOT (x IN (FROM …) AND y)` keeps no row then, and not those
/// that `y` is false of (measured). Elsewhere a row is kept or not as [`filtered`] says.
/// `under` says that a `NOT` stands around it, and `beside` that an `AND` or `OR` stands
/// between the two.
pub open spec fn null_decides(q: Asked, of: Expr, under: bool, beside: bool) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => exists|i: int|
            0 <= i < parts@.len() && null_decides(q, #[trigger] parts@[i], under, under),
        Says::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && null_decides(q, #[trigger] parts@[i], under, under),
        Says::Not(x) => null_decides(q, *x, true, beside),
        Says::InQuery(x, _, sub) => beside && null_found(
            q,
            *x,
            one_column(q.env, q.now, q.events, *sub),
        ),
        _ => false,
    }
}

/// Whether a condition is `AND` or `OR`, `NOT` before it or not.
pub open spec fn is_logic(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(_) | Says::Any(_) => true,
        Says::Not(x) => is_logic(*x),
        _ => false,
    }
}

/// The truth of a `WHERE`'s condition. What [`decided`] works out is that.
/// Then a null part of an `AND` makes it null, and a null part of an `OR` is
/// dropped, wherever the two stand in the condition: "in WHERE `null AND x` is
/// null whatever x is".
pub open spec fn filtered(q: Asked, of: Expr) -> Truth
    decreases of, 2nat, 0nat,
{
    match of.says {
        Says::All(parts) => if decided(q, of, false) {
            Truth::False
        } else if null_for_all(q, of) {
            Truth::Unknown
        } else {
            if lists_side(q, of) {
                folded(
                    true,
                    filtered_all(q, of, parts@.len()),
                    held_lists(values_to(q, of, parts@.len())),
                    dropped_sides(q, of, parts@.len()),
                    parts@.len(),
                )
            } else {
                all(filtered_all(q, of, parts@.len()))
            }
        },
        Says::Any(parts) => if decided(q, of, true) {
            Truth::True
        } else if null_for_all(q, of) {
            Truth::Unknown
        } else {
            if lists_side(q, of) {
                folded(
                    false,
                    filtered_any(q, of, parts@.len()),
                    held_lists(values_to(q, of, parts@.len())),
                    dropped_sides(q, of, parts@.len()),
                    parts@.len(),
                )
            } else {
                any(filtered_any(q, of, parts@.len()))
            }
        },
        // Of one test of a casing the engine writes the `NOT` with it
        // ([`negation_truth`]); of any other `AND` or `OR` it is the `not`.
        Says::Not(x) => if one_test(q, *x) is None && is_logic(*x) {
            not(filtered(q, *x))
        } else {
            holds(q, of)
        },
        _ => holds(q, of),
    }
}

/// Which of the first `n` sides of an `AND` or `OR` a `WHERE` drops: the constant that gives
/// the others back, and of an `OR` a null.
pub open spec fn dropped_sides(q: Asked, of: Expr, n: nat) -> Seq<bool> {
    Seq::new(
        n,
        |i: int|
            match of.says {
                Says::All(parts) => decided(q, parts@[i], true),
                Says::Any(parts) => decided(q, parts@[i], false) || null_for_all(q, parts@[i]),
                _ => false,
            },
    )
}

/// What the part at `i` of an `AND` is to it in a `WHERE`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub open spec fn filtered_all_part(q: Asked, of: Expr, i: int) -> Truth
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::All(parts) => if 0 <= i < parts@.len() {
            if lone_in(parts@[i]) {
                open_in(q, parts@[i])
            } else {
                filtered(q, parts@[i])
            }
        } else {
            Truth::Unknown
        },
        _ => Truth::Unknown,
    }
}

/// What the part at `i` of an `OR` is to it in a `WHERE`. A part that is null for
/// all is gone, which `False` is to an `OR`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub open spec fn filtered_any_part(q: Asked, of: Expr, i: int) -> Truth
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::Any(parts) => if 0 <= i < parts@.len() && !null_for_all(q, parts@[i]) {
            if one_of_several(parts@, i) || one_of_several_others(q, parts@, i) {
                computed_equals(q, parts@[i])
            } else if lone_in(parts@[i]) {
                open_in(q, parts@[i])
            } else {
                filtered(q, parts@[i])
            }
        } else {
            Truth::False
        },
        _ => Truth::Unknown,
    }
}

/// What the first `n` parts of an `AND` are to it in a `WHERE`.
pub open spec fn filtered_all(q: Asked, of: Expr, n: nat) -> Seq<Truth>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        filtered_all(q, of, (n - 1) as nat).push(filtered_all_part(q, of, n - 1))
    }
}

/// What the first `n` parts of an `OR` are to it in a `WHERE`.
pub open spec fn filtered_any(q: Asked, of: Expr, n: nat) -> Seq<Truth>
    decreases of, 1nat, n,
{
    if n == 0 {
        Seq::empty()
    } else {
        filtered_any(q, of, (n - 1) as nat).push(filtered_any_part(q, of, n - 1))
    }
}

/// "WHERE keeps what is true."
pub open spec fn kept(q: Asked, of: Expr) -> bool {
    filtered(q, of) is True
}

// Unfolding ------------------------------------------------------------------------------
// One application unfolds `value` once. These say what its lists hold, and what
// the next step of a count is.
/// A pattern that spells a text has it as its one text.
pub proof fn lemma_only_text(pattern: Text, regex: bool, w: Text)
    requires
        spells(pattern, regex, w),
    ensures
        only_text(pattern, regex) == Some(w),
{
    let other = choose|v: Text| #[trigger] spells(pattern, regex, v);
    if regex {
        assert(lucene_matches(pattern, Case::Exact, other));
    } else {
        assert(glob_matches(pattern, Case::Exact, other));
    }
}

/// The values of parts are those of each part.
pub proof fn lemma_values_to(q: Asked, of: Expr, n: nat)
    ensures
        values_to(q, of, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] values_to(q, of, n)[i] == value_at(q, of, i),
    decreases n,
{
    if n > 0 {
        lemma_values_to(q, of, (n - 1) as nat);
    }
}

/// The types of arguments are those of each argument.
pub proof fn lemma_types_to(cols: Columns, of: Expr, n: nat)
    ensures
        types_to(cols, of, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] types_to(cols, of, n)[i] == type_at(cols, of, i),
    decreases n,
{
    if n > 0 {
        lemma_types_to(cols, of, (n - 1) as nat);
    }
}

/// Arguments give no list where each of them gives none.
pub proof fn lemma_singles_to(cols: Columns, of: Expr, n: nat)
    ensures
        singles_to(cols, of, n) <==> forall|i: int|
            0 <= i < n ==> #[trigger] single_at(cols, of, i),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_singles_to(cols, of, before);
        assert(singles_to(cols, of, n) == (singles_to(cols, of, before) && single_at(
            cols,
            of,
            n - 1,
        )));
        if singles_to(cols, of, n) {
            assert forall|i: int| 0 <= i < n implies #[trigger] single_at(cols, of, i) by {
                if i < before {
                }
            }
        }
    }
}

/// What the parts of an `OR` are to it, part by part.
#[verifier::spinoff_prover]
pub proof fn lemma_any_parts(q: Asked, of: Expr, n: nat)
    ensures
        any_parts(q, of, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] any_parts(q, of, n)[i] == any_part(q, of, i),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_any_parts(q, of, before);
        let so_far = any_parts(q, of, before);
        let last = any_part(q, of, n - 1);
        assert(any_parts(q, of, n) == so_far.push(last));
    }
}

/// What [`lists_side`] is.
#[verifier::spinoff_prover]
pub proof fn lemma_lists_side(q: Asked, of: Expr)
    ensures
        lists_side(q, of) == some_list(values_to(q, of, sides(of))),
{
    hide(some_list);
    reveal(lists_side);
}

/// What [`constant_sides`] holds.
pub proof fn lemma_constant_sides(q: Asked, of: Expr, n: nat)
    ensures
        constant_sides(q, of, n).len() == n,
        forall|i: int|
            #![trigger constant_sides(q, of, n)[i]]
            0 <= i < n ==> constant_sides(q, of, n)[i] == match of.says {
                Says::All(parts) => i < parts@.len() && simplified(q, parts@[i], true),
                Says::Any(parts) => i < parts@.len() && simplified(q, parts@[i], false),
                _ => false,
            },
    decreases n,
{
    if n > 0 {
        lemma_constant_sides(q, of, (n - 1) as nat);
    }
}

/// What [`alone_tests`] holds.
#[verifier::spinoff_prover]
pub proof fn lemma_alone_tests(q: Asked, of: Expr, n: nat)
    ensures
        alone_tests(q, of, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] alone_tests(q, of, n)[i] == alone_at(q, of, i),
    decreases n,
{
    hide(alone_tests);
    hide(alone_at);
    lemma_alone_step(q, of, n);
    if n > 0 {
        lemma_alone_tests(q, of, (n - 1) as nat);
    }
}

/// One step of [`alone_tests`].
#[verifier::spinoff_prover]
proof fn lemma_alone_step(q: Asked, of: Expr, n: nat)
    ensures
        alone_tests(q, of, n) == if n == 0 {
            Seq::empty()
        } else {
            alone_tests(q, of, (n - 1) as nat).push(alone_at(q, of, n - 1))
        },
{
}

/// What the parts of an `AND` are to it in a `WHERE`, part by part.
#[verifier::spinoff_prover]
pub proof fn lemma_filtered_all(q: Asked, of: Expr, n: nat)
    ensures
        filtered_all(q, of, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] filtered_all(q, of, n)[i] == filtered_all_part(q, of, i),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_filtered_all(q, of, before);
        let so_far = filtered_all(q, of, before);
        let last = filtered_all_part(q, of, n - 1);
        assert(filtered_all(q, of, n) == so_far.push(last));
    }
}

/// What the parts of an `OR` are to it in a `WHERE`, part by part.
#[verifier::spinoff_prover]
pub proof fn lemma_filtered_any(q: Asked, of: Expr, n: nat)
    ensures
        filtered_any(q, of, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] filtered_any(q, of, n)[i] == filtered_any_part(q, of, i),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_filtered_any(q, of, before);
        let so_far = filtered_any(q, of, before);
        let last = filtered_any_part(q, of, n - 1);
        assert(filtered_any(q, of, n) == so_far.push(last));
    }
}

/// One more part of an `AND` adds what it says.
pub proof fn lemma_facts_to(q: Asked, of: Expr, parts: Seq<Expr>, n: nat)
    requires
        of.says matches Says::All(of_parts) && of_parts@ == parts,
        n < parts.len(),
    ensures
        facts_to(q, of, 0) == Seq::<Fact>::empty(),
        facts_to(q, of, n + 1) == facts_to(q, of, n) + facts(q, parts[n as int]),
{
}

/// One more step of a chain applies its operator, to the values and the types.
pub proof fn lemma_chain_step(q: Asked, of: Expr, first: Expr, rest: Seq<(Sign, Expr)>, n: nat)
    requires
        of.says matches Says::Chain(f, r) && *f == first && r@ == rest,
        n < rest.len(),
    ensures
        chain_value(q, of, 0) == value(q, first),
        chain_type(q.cols, of, 0) == type_of(q.cols, first),
        chain_value(q, of, n + 1) == unsigned_floor(
            unsigned_after(first, rest, n + 1),
            operate(
                q,
                rest[n as int].0,
                chain_value(q, of, n),
                chain_type(q.cols, of, n),
                if n == 0 {
                    operand_name(q.cols, first)
                } else {
                    "?"@
                },
                value(q, rest[n as int].1),
                type_of(q.cols, rest[n as int].1),
                operand_name(q.cols, rest[n as int].1),
            ),
        ),
        chain_type(q.cols, of, n + 1) == joined_type(
            chain_type(q.cols, of, n),
            type_of(q.cols, rest[n as int].1),
        ),
{
}

/// One branch of `CASE`: a condition and its value, or the `else`.
pub proof fn lemma_case_step(q: Asked, of: Expr, args: Seq<Expr>, i: nat)
    requires
        of.says matches Says::Call(c) && c.args@ == args,
    ensures
        i >= args.len() ==> case_from(q, of, i) is Missing,
        i + 1 == args.len() ==> case_from(q, of, i) == case_value(
            type_of(q.cols, of),
            value(q, args[i as int]),
        ),
        i + 1 < args.len() ==> case_from(q, of, i) == if holds(q, args[i as int]) is True {
            case_value(type_of(q.cols, of), value(q, args[i as int + 1]))
        } else {
            case_from(q, of, i + 2)
        },
{
}

/// A condition's value gives its truth back.
pub proof fn lemma_truth_of_value(t: Truth)
    ensures
        as_truth(as_value(t)) == t,
{
}

// Telling ones -------------------------------------------------------------------------
/// `NOT null` is unknown.
proof fn not_null(q: Asked, null: Expr, no: Expr)
    requires
        null.says is Null,
        no.says matches Says::Not(x) && *x == null,
    ensures
        holds(q, no) is Unknown,
{
    assert(holds(q, null) is Unknown);
    lemma_truth_of_value(negation_truth(q, null));
}

/// `WHERE null AND x` is null whatever `x` is, unless it is decided before a
/// row is read.
proof fn null_and_anything(q: Asked, null: Expr, both: Expr)
    requires
        null.says is Null,
        both.says matches Says::All(parts) && parts@.len() == 2 && parts@[0] == null,
        !decided(q, both, false),
    ensures
        filtered(q, both) is Unknown,
{
    assert(null_for_all(q, null));
    assert(null_for_all(q, both)) by {
        if let Says::All(parts) = both.says {
            assert(null_for_all(q, parts@[0]));
        }
    }
}

/// A power of two is positive.
proof fn power_is_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        power_is_positive((n - 1) as nat);
    }
}

/// `n == 1 AND n == 2` is false, also where `n` is missing.
proof fn two_values_of_one_column(q: Asked, x: Value, y: Value)
    requires
        x == Value::Int(1),
        y == Value::Int(2),
    ensures
        contradicted(
            q,
            seq![
                Fact { name: (Seq::empty(), "n"@), op: Compare::Eq, constant: x },
                Fact { name: (Seq::empty(), "n"@), op: Compare::Eq, constant: y },
            ],
        ),
{
    let facts = seq![
        Fact { name: (Seq::empty(), "n"@), op: Compare::Eq, constant: x },
        Fact { name: (Seq::empty(), "n"@), op: Compare::Eq, constant: y },
    ];
    assert(key(x) != key(y)) by {
        power_is_positive(1074);
    }
    reveal(contradicted);
    assert(meet(q, Compare::Eq, x, y) is False);
    assert(facts[0].op is Eq && facts[0].name == facts[1].name);
}

/// A list of several beside `==` is unknown.
proof fn list_beside_equals(q: Asked, a: Value, b: Value, c: Value)
    ensures
        meet(q, Compare::Eq, Value::List(seq![a, b]), c) is Unknown,
{
    assert(one(Value::List(seq![a, b])) == Value::List(seq![a, b]));
}

/// A null beside a comparison is unknown, also under `!=`.
proof fn null_beside_comparisons(q: Asked, a: Value)
    ensures
        meet(q, Compare::Eq, Value::Missing, a) is Unknown,
        meet(q, Compare::Lt, a, Value::Missing) is Unknown,
        negate_if(true, meet(q, Compare::Ne, Value::Missing, a)) is Unknown,
{
}

/// `%` is the row of the profile, which says `-7 % 2` is -1.
proof fn rest_is_the_row(q: Asked, x: Value, y: Value)
    requires
        x == Value::Int(-7),
        y == Value::Int(2),
    ensures
        operate(q, Sign::Modulo, x, Ty::Int, "n"@, y, Ty::Int, "?"@) == narrow(
            Ty::Int,
            of_row(q, "operator"@, "mod"@, seq![x, y]),
        ),
{
    reveal(operate);
}

/// Whole numbers divide to a whole number where their types say so, and where
/// only the mapping does, as the environment chooses.
proof fn division_of_whole_numbers(e: Env)
    ensures
        quotient(e, Ty::Int, Ty::Int, "n"@, "?"@) is Truncate,
        quotient(e, Ty::Int, Ty::Double, "n"@, "?"@) is Real,
        second(e, "esql:whole_numbers:"@ + "n"@) ==> quotient(
            e,
            Ty::Unknown,
            Ty::Int,
            "n"@,
            "?"@,
        ) is Real,
{
}

/// A result past 32 bits is null for `integer`, and not for `long`.
proof fn past_thirty_two_bits()
    ensures
        narrow(Ty::Int, Value::Int(2_147_483_648)) is Missing,
        narrow(Ty::Long, Value::Int(2_147_483_648)) == Value::Int(2_147_483_648),
{
}

/// `s IN ("a", null)` is unknown for any `s` but `a`, and true for `a`.
proof fn in_with_null()
    ensures
        among(seq![Truth::False, Truth::Unknown]) is Unknown,
        among(seq![Truth::True, Truth::Unknown]) is True,
{
    let none = seq![Truth::False, Truth::Unknown];
    assert(none[1] is Unknown);
    assert(none.contains(Truth::Unknown));
    let found = seq![Truth::True, Truth::Unknown];
    assert(found[0] is True);
    assert(found.contains(Truth::True));
}

/// Nothing is in an empty subquery, not even a null.
proof fn nothing_in_nothing(q: Asked)
    ensures
        in_column(q, Value::Missing, Seq::empty()) is False,
{
    reveal(in_column);
    assert(Seq::<Value>::empty().map_values(|w: Value| meet(q, Compare::Eq, Value::Missing, w))
        =~= Seq::<Truth>::empty());
}

/// A date loses what is past its milliseconds.
proof fn past_the_milliseconds()
    ensures
        millis(1_000_000_123_456) == 1_000_000_000_000,
{
}

} // verus!
