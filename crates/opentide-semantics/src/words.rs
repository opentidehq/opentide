//! The words a module's options take. Those of an option that may be open say
//! how an environment writes them ([`Word`]).
//!
//! They are types an implementation can hold as well, so that its options are
//! the definition's; nothing here runs.
use vstd::prelude::*;

use crate::truth::Truth;
use crate::value::{Text, Value};

verus! {

/// What an option can be: "every value the key takes is one" of an open
/// value's candidates, so an environment names it by its value.
pub trait Word: Sized {
    /// The value that stands for it.
    spec fn word(self) -> Value;
}

impl Word for bool {
    open spec fn word(self) -> Value {
        Value::Bool(self)
    }
}

impl Word for nat {
    open spec fn word(self) -> Value {
        Value::Int(self as int)
    }
}

/// The only whole numbers that are options are durations.
impl Word for int {
    open spec fn word(self) -> Value {
        Value::Duration(self)
    }
}

impl Word for Value {
    open spec fn word(self) -> Value {
        self
    }
}

impl Word for Text {
    open spec fn word(self) -> Value {
        Value::Str(self)
    }
}

impl Word for Truth {
    open spec fn word(self) -> Value {
        match self {
            Truth::True => Value::Bool(true),
            Truth::False => Value::Bool(false),
            Truth::Unknown => Value::Str("unknown"@),
        }
    }
}

/// What a row with a missing key does.
#[derive(Clone, Copy, Debug)]
pub enum MissingKey {
    /// "A value like any other, equal to itself."
    Same,
    /// The row "is not in the result, nor read".
    Drop,
    /// "It matches no other row and stays."
    Alone,
}

impl Word for MissingKey {
    open spec fn word(self) -> Value {
        match self {
            MissingKey::Same => Value::Str("same"@),
            MissingKey::Drop => Value::Str("drop"@),
            MissingKey::Alone => Value::Str("alone"@),
        }
    }
}

/// "What a key of several values does."
#[derive(Clone, Copy, Debug)]
pub enum ListKey {
    /// "It is one value."
    Whole,
    /// "It counts as missing."
    Missing,
    /// "The row is in the group of each different element."
    Each,
    /// "The row is in the group of each element once per time the element
    /// stands in the list."
    Every,
}

impl Word for ListKey {
    open spec fn word(self) -> Value {
        match self {
            ListKey::Whole => Value::Str("whole"@),
            ListKey::Missing => Value::Str("missing"@),
            ListKey::Each => Value::Str("each"@),
            ListKey::Every => Value::Str("every"@),
        }
    }
}

/// The grammar of a calendar's expression. It is never open.
#[derive(Clone, Copy, Debug)]
pub enum Grammar {
    /// "Five fields, Splunk's."
    Cron,
    /// "Six or seven, Graylog's."
    Quartz,
    /// "RFC 5545's recurrence rule, Datadog's."
    Rrule,
}

impl Word for Grammar {
    open spec fn word(self) -> Value {
        match self {
            Grammar::Cron => Value::Str("cron"@),
            Grammar::Quartz => Value::Str("quartz"@),
            Grammar::Rrule => Value::Str("rrule"@),
        }
    }
}

/// Which ends belong to a window.
#[derive(Clone, Copy, Debug)]
pub enum Edges {
    /// Both.
    Closed,
    /// The first.
    RightOpen,
    /// The last.
    LeftOpen,
    /// Neither.
    Open,
}

impl Word for Edges {
    open spec fn word(self) -> Value {
        match self {
            Edges::Closed => Value::Str("[]"@),
            Edges::RightOpen => Value::Str("[)"@),
            Edges::LeftOpen => Value::Str("(]"@),
            Edges::Open => Value::Str("()"@),
        }
    }
}

/// Which time of an event a window is of.
#[derive(Clone, Copy, Debug)]
pub enum Clock {
    /// When it happened.
    Time,
    /// When it became searchable.
    Arrived,
}

impl Word for Clock {
    open spec fn word(self) -> Value {
        match self {
            Clock::Time => Value::Str("time"@),
            Clock::Arrived => Value::Str("arrived"@),
        }
    }
}

/// The direction of an order.
#[derive(Clone, Copy, Debug)]
pub enum Dir {
    /// The least first.
    Asc,
    /// The greatest first.
    Desc,
}

impl Word for Dir {
    open spec fn word(self) -> Value {
        match self {
            Dir::Asc => Value::Str("asc"@),
            Dir::Desc => Value::Str("desc"@),
        }
    }
}

/// Where a missing value stands in an order.
#[derive(Clone, Copy, Debug)]
pub enum Place {
    /// First, whatever the direction.
    First,
    /// Last.
    Last,
}

impl Word for Place {
    open spec fn word(self) -> Value {
        match self {
            Place::First => Value::Str("first"@),
            Place::Last => Value::Str("last"@),
        }
    }
}

/// Whether something stays.
#[derive(Clone, Copy, Debug)]
pub enum DropKeep {
    /// It goes.
    Drop,
    /// It stays.
    Keep,
}

impl Word for DropKeep {
    open spec fn word(self) -> Value {
        match self {
            DropKeep::Drop => Value::Str("drop"@),
            DropKeep::Keep => Value::Str("keep"@),
        }
    }
}

/// What `expand` makes of a map.
#[derive(Clone, Copy, Debug)]
pub enum Maps {
    /// One element.
    One,
    /// "One row per key, each a map of one key."
    Entries,
}

impl Word for Maps {
    open spec fn word(self) -> Value {
        match self {
            Maps::One => Value::Str("one"@),
            Maps::Entries => Value::Str("entries"@),
        }
    }
}

/// What `max_groups` does to the groups that stay.
#[derive(Clone, Copy, Debug)]
pub enum PastGroups {
    /// They are whole.
    Whole,
    /// They "may lack rows".
    Partial,
}

impl Word for PastGroups {
    open spec fn word(self) -> Value {
        match self {
            PastGroups::Whole => Value::Str("whole"@),
            PastGroups::Partial => Value::Str("partial"@),
        }
    }
}

/// "Whether no input still gives a row."
#[derive(Clone, Copy, Debug)]
pub enum OnEmpty {
    /// It does.
    Row,
    /// It does not.
    None,
}

impl Word for OnEmpty {
    open spec fn word(self) -> Value {
        match self {
            OnEmpty::Row => Value::Str("row"@),
            OnEmpty::None => Value::Str("none"@),
        }
    }
}

/// "What a distance equal to the limit does."
#[derive(Clone, Copy, Debug)]
pub enum Edge {
    /// It is within the limit.
    Stays,
    /// It is past it.
    Splits,
}

impl Word for Edge {
    open spec fn word(self) -> Value {
        match self {
            Edge::Stays => Value::Str("stays"@),
            Edge::Splits => Value::Str("splits"@),
        }
    }
}

/// What rows tied with the last one kept do.
#[derive(Clone, Copy, Debug)]
pub enum KeepTies {
    /// "The engine picks."
    Pick,
    /// They all stay.
    All,
}

impl Word for KeepTies {
    open spec fn word(self) -> Value {
        match self {
            KeepTies::Pick => Value::Str("pick"@),
            KeepTies::All => Value::Str("all"@),
        }
    }
}

/// What the rows past a `keep` do.
#[derive(Clone, Copy, Debug)]
pub enum PastKeep {
    /// They are cut.
    Cut,
    /// "The run gives no rows."
    Fail,
    /// "The platform turns the rule off."
    Off,
}

impl Word for PastKeep {
    open spec fn word(self) -> Value {
        match self {
            PastKeep::Cut => Value::Str("cut"@),
            PastKeep::Fail => Value::Str("fail"@),
            PastKeep::Off => Value::Str("off"@),
        }
    }
}

/// What the input rows past the `max` of an `apply` do.
#[derive(Clone, Copy, Debug)]
pub enum PastApply {
    /// They are not run.
    Cut,
    /// The run gives no rows.
    Fail,
}

impl Word for PastApply {
    open spec fn word(self) -> Value {
        match self {
            PastApply::Cut => Value::Str("cut"@),
            PastApply::Fail => Value::Str("fail"@),
        }
    }
}

/// "Whose value stays" when a column is on both sides, unless it is missing.
#[derive(Clone, Copy, Debug)]
pub enum Clash {
    /// The left's.
    Left,
    /// The right's.
    Right,
}

impl Word for Clash {
    open spec fn word(self) -> Value {
        match self {
            Clash::Left => Value::Str("left"@),
            Clash::Right => Value::Str("right"@),
        }
    }
}

/// How tied rows stand in a sequence.
#[derive(Clone, Copy, Debug)]
pub enum StepTies {
    /// "Never in order."
    Apart,
    /// "In every order."
    Together,
    /// "The engine breaks each tie once."
    Pick,
}

impl Word for StepTies {
    open spec fn word(self) -> Value {
        match self {
            StepTies::Apart => Value::Str("apart"@),
            StepTies::Together => Value::Str("together"@),
            StepTies::Pick => Value::Str("pick"@),
        }
    }
}

/// "Which occurrences are output."
#[derive(Clone, Copy, Debug)]
pub enum PickKind {
    /// "All occurrences."
    Every,
    /// "Per key, one that the engine picks."
    One,
    /// "What a state machine finds that reads rows once, in order."
    Pending,
}

impl Word for PickKind {
    open spec fn word(self) -> Value {
        match self {
            PickKind::Every => Value::Str("every"@),
            PickKind::One => Value::Str("one"@),
            PickKind::Pending => Value::Str("pending"@),
        }
    }
}

/// What a deviation is of.
#[derive(Clone, Copy, Debug)]
pub enum Over {
    /// A sample: n - 1.
    Sample,
    /// The whole population: n.
    Population,
}

impl Word for Over {
    open spec fn word(self) -> Value {
        match self {
            Over::Sample => Value::Str("sample"@),
            Over::Population => Value::Str("population"@),
        }
    }
}

/// "What a sample of one value gives."
#[derive(Clone, Copy, Debug)]
pub enum OfOne {
    /// No value.
    Missing,
    /// 0.
    Zero,
}

impl Word for OfOne {
    open spec fn word(self) -> Value {
        match self {
            OfOne::Missing => Value::Str("missing"@),
            OfOne::Zero => Value::Int(0),
        }
    }
}

/// How a percentile is read.
#[derive(Clone, Copy, Debug)]
pub enum Method {
    /// The value at the nearest rank.
    Nearest,
    /// Between the two around it.
    Linear,
}

impl Word for Method {
    open spec fn word(self) -> Value {
        match self {
            Method::Nearest => Value::Str("nearest"@),
            Method::Linear => Value::Str("linear"@),
        }
    }
}

/// How many must match.
#[derive(Clone, Copy, Debug)]
pub enum Quantor {
    /// One.
    Any,
    /// Every one.
    All,
}

impl Word for Quantor {
    open spec fn word(self) -> Value {
        match self {
            Quantor::Any => Value::Str("any"@),
            Quantor::All => Value::Str("all"@),
        }
    }
}

/// What a pattern must match.
#[derive(Clone, Copy, Debug)]
pub enum Span {
    /// "The whole text."
    Whole,
    /// "Anywhere."
    Part,
}

impl Word for Span {
    open spec fn word(self) -> Value {
        match self {
            Span::Whole => Value::Str("whole"@),
            Span::Part => Value::Str("part"@),
        }
    }
}

/// What stands for any text in a glob.
#[derive(Clone, Copy, Debug)]
pub enum Wildcards {
    /// `*` any run, `?` one character.
    StarMark,
    /// `*` only.
    Star,
    /// SQL's `%` and `_`.
    Sql,
}

impl Word for Wildcards {
    open spec fn word(self) -> Value {
        match self {
            Wildcards::StarMark => Value::Str("*?"@),
            Wildcards::Star => Value::Str("*"@),
            Wildcards::Sql => Value::Str("%_"@),
        }
    }
}

/// Whose regular expressions.
#[derive(Clone, Copy, Debug)]
pub enum Dialect {
    /// RE2's.
    Re2,
    /// PCRE's.
    Pcre,
    /// Java's.
    Java,
    /// Lucene's.
    Lucene,
    /// Those of Rust's `regex`.
    Rust,
    /// Oniguruma's.
    Oniguruma,
    /// Those of KQL's engine, which are RE2's with Unicode's letters.
    Kusto,
}

impl Word for Dialect {
    open spec fn word(self) -> Value {
        match self {
            Dialect::Re2 => Value::Str("re2"@),
            Dialect::Pcre => Value::Str("pcre"@),
            Dialect::Java => Value::Str("java"@),
            Dialect::Lucene => Value::Str("lucene"@),
            Dialect::Rust => Value::Str("rust"@),
            Dialect::Oniguruma => Value::Str("oniguruma"@),
            Dialect::Kusto => Value::Str("kusto"@),
        }
    }
}

/// How a value's words must stand in the text.
#[derive(Clone, Copy, Debug)]
pub enum WordPart {
    /// As written, and no word crosses either end.
    Whole,
    /// No word crosses its start.
    Prefix,
    /// No word crosses its end.
    Suffix,
    /// In a row, whatever separates them.
    Phrase,
    /// All of them, in any order.
    AllWords,
}

impl Word for WordPart {
    open spec fn word(self) -> Value {
        match self {
            WordPart::Whole => Value::Str("whole"@),
            WordPart::Prefix => Value::Str("prefix"@),
            WordPart::Suffix => Value::Str("suffix"@),
            WordPart::Phrase => Value::Str("phrase"@),
            WordPart::AllWords => Value::Str("all_words"@),
        }
    }
}

/// What letter case does.
#[derive(Clone, Copy, Debug)]
pub enum Case {
    /// It counts.
    Exact,
    /// A to Z are a to z.
    Ascii,
    /// Unicode's simple folding.
    Simple,
    /// Unicode's full folding.
    Full,
}

impl Word for Case {
    open spec fn word(self) -> Value {
        match self {
            Case::Exact => Value::Str("exact"@),
            Case::Ascii => Value::Str("ascii"@),
            Case::Simple => Value::Str("simple"@),
            Case::Full => Value::Str("full"@),
        }
    }
}

/// What both sides of a test are converted to.
#[derive(Clone, Copy, Debug)]
pub enum As {
    /// A number.
    Number,
    /// A text.
    Str,
    /// A boolean.
    Bool,
    /// A time.
    Time,
    /// An address.
    Ip,
    /// "Numbers when both sides read as numbers, else text."
    Auto,
}

impl Word for As {
    open spec fn word(self) -> Value {
        match self {
            As::Number => Value::Str("number"@),
            As::Str => Value::Str("string"@),
            As::Bool => Value::Str("bool"@),
            As::Time => Value::Str("time"@),
            As::Ip => Value::Str("ip"@),
            As::Auto => Value::Str("auto"@),
        }
    }
}

/// What a tested list of several values does.
#[derive(Clone, Copy, Debug)]
pub enum Elements {
    /// "Some element matches."
    Any,
    /// "Every element does."
    All,
    /// "The list counts as missing."
    Single,
    /// "It is compared as one value."
    Whole,
}

impl Word for Elements {
    open spec fn word(self) -> Value {
        match self {
            Elements::Any => Value::Str("any"@),
            Elements::All => Value::Str("all"@),
            Elements::Single => Value::Str("single"@),
            Elements::Whole => Value::Str("whole"@),
        }
    }
}

/// What the alerts past a cap do.
#[derive(Clone, Copy, Debug)]
pub enum PastCap {
    /// They are lost.
    Drop,
    /// One more alert holds them.
    Rest,
    /// One more alert holds the whole result.
    All,
    /// They wait for a later run.
    Fold,
}

impl Word for PastCap {
    open spec fn word(self) -> Value {
        match self {
            PastCap::Drop => Value::Str("drop"@),
            PastCap::Rest => Value::Str("rest"@),
            PastCap::All => Value::Str("all"@),
            PastCap::Fold => Value::Str("fold"@),
        }
    }
}

/// What the length of a text counts.
#[derive(Clone, Copy, Debug)]
pub enum TextUnit {
    /// UTF-8 bytes.
    Byte,
    /// UTF-16 code units.
    Utf16,
    /// Code points.
    Char,
}

impl Word for TextUnit {
    open spec fn word(self) -> Value {
        match self {
            TextUnit::Byte => Value::Str("byte"@),
            TextUnit::Utf16 => Value::Str("utf16"@),
            TextUnit::Char => Value::Str("char"@),
        }
    }
}

/// Which end of a text.
#[derive(Clone, Copy, Debug)]
pub enum TextSide {
    /// Both.
    Both,
    /// The start.
    Start,
    /// The end.
    End,
}

impl Word for TextSide {
    open spec fn word(self) -> Value {
        match self {
            TextSide::Both => Value::Str("both"@),
            TextSide::Start => Value::Str("start"@),
            TextSide::End => Value::Str("end"@),
        }
    }
}

/// What a pattern that does not match gives.
#[derive(Clone, Copy, Debug)]
pub enum NoMatch {
    /// No value.
    Missing,
    /// An empty text, or an empty list.
    Empty,
}

impl Word for NoMatch {
    open spec fn word(self) -> Value {
        match self {
            NoMatch::Missing => Value::Str("missing"@),
            NoMatch::Empty => Value::Str("empty"@),
        }
    }
}

/// What a text past a length gives.
#[derive(Clone, Copy, Debug)]
pub enum PastLength {
    /// Its start.
    Cut,
    /// No value.
    Missing,
}

impl Word for PastLength {
    open spec fn word(self) -> Value {
        match self {
            PastLength::Cut => Value::Str("cut"@),
            PastLength::Missing => Value::Str("missing"@),
        }
    }
}

/// What a conversion that fails gives.
#[derive(Clone, Copy, Debug)]
pub enum OnFail {
    /// No value.
    Missing,
    /// "Fails the run."
    Error,
}

impl Word for OnFail {
    open spec fn word(self) -> Value {
        match self {
            OnFail::Missing => Value::Str("missing"@),
            OnFail::Error => Value::Str("error"@),
        }
    }
}

/// What a URL with a broken escape gives.
#[derive(Clone, Copy, Debug)]
pub enum OnUrlFail {
    /// No value.
    Missing,
    /// Fails the run.
    Error,
    /// The text unchanged.
    Keep,
}

impl Word for OnUrlFail {
    open spec fn word(self) -> Value {
        match self {
            OnUrlFail::Missing => Value::Str("missing"@),
            OnUrlFail::Error => Value::Str("error"@),
            OnUrlFail::Keep => Value::Str("keep"@),
        }
    }
}

/// What a whole number does with a fraction.
#[derive(Clone, Copy, Debug)]
pub enum Fraction {
    /// It is cut off, towards zero.
    Cut,
    /// It goes down.
    Floor,
    /// It is rounded, a half away from zero.
    Round,
    /// It makes the result missing.
    Missing,
}

impl Word for Fraction {
    open spec fn word(self) -> Value {
        match self {
            Fraction::Cut => Value::Str("cut"@),
            Fraction::Floor => Value::Str("floor"@),
            Fraction::Round => Value::Str("round"@),
            Fraction::Missing => Value::Str("missing"@),
        }
    }
}

/// What a division gives.
#[derive(Clone, Copy, Debug)]
pub enum Quotient {
    /// A real number.
    Real,
    /// A whole one, towards zero.
    Truncate,
    /// A whole one, down.
    Floor,
}

impl Word for Quotient {
    open spec fn word(self) -> Value {
        match self {
            Quotient::Real => Value::Str("real"@),
            Quotient::Truncate => Value::Str("truncate"@),
            Quotient::Floor => Value::Str("floor"@),
        }
    }
}

/// Which whole division a remainder is of.
#[derive(Clone, Copy, Debug)]
pub enum Whole {
    /// The one towards zero.
    Truncate,
    /// The one that goes down.
    Floor,
}

impl Word for Whole {
    open spec fn word(self) -> Value {
        match self {
            Whole::Truncate => Value::Str("truncate"@),
            Whole::Floor => Value::Str("floor"@),
        }
    }
}

/// Where a half is rounded to.
#[derive(Clone, Copy, Debug)]
pub enum Half {
    /// Away from zero.
    Away,
    /// To the even neighbour.
    Even,
    /// Up.
    Up,
}

impl Word for Half {
    open spec fn word(self) -> Value {
        match self {
            Half::Away => Value::Str("away"@),
            Half::Even => Value::Str("even"@),
            Half::Up => Value::Str("up"@),
        }
    }
}

/// What a `+` of a URL becomes.
#[derive(Clone, Copy, Debug)]
pub enum Plus {
    /// It stays.
    Keep,
    /// A space.
    Space,
}

impl Word for Plus {
    open spec fn word(self) -> Value {
        match self {
            Plus::Keep => Value::Str("keep"@),
            Plus::Space => Value::Str("space"@),
        }
    }
}

/// Which rows a join gives.
#[derive(Clone, Copy, Debug)]
pub enum JoinKind {
    /// The pairs.
    Inner,
    /// And the left rows alone.
    Left,
    /// And the right rows alone.
    Right,
    /// And both.
    Full,
    /// The left rows with a match.
    Semi,
    /// The left rows without one.
    Anti,
}

/// How a box plan answers.
#[derive(Clone, Copy, Debug)]
pub enum BoxRows {
    /// "Each input row gives one row."
    Each,
    /// "Some of them do."
    Some,
    /// "Any table."
    Any,
}

/// What a box's answer depends on.
#[derive(Clone, Copy, Debug)]
pub enum Depends {
    /// Its arguments.
    Args,
    /// The rows of its group.
    Group,
    /// The whole table.
    Table,
    /// Something outside the module.
    Outside,
}

/// "Whether equal inputs give equal answers."
#[derive(Clone, Copy, Debug)]
pub enum Repeats {
    /// They do.
    Always,
    /// Within one run.
    Run,
    /// Not surely.
    Never,
}

/// What a box does when it fails.
#[derive(Clone, Copy, Debug)]
pub enum OnFailure {
    /// It gives no value.
    Missing,
    /// The row goes.
    Drop,
    /// The run gives no rows.
    Fail,
}

/// What an alert is about.
#[derive(Clone, Copy, Debug)]
pub enum Unit {
    /// The run's rows.
    Run,
    /// Each row.
    Row,
    /// Each event.
    Event,
    /// Each group of rows.
    Group,
}

/// How a count is compared.
#[derive(Clone, Copy, Debug)]
pub enum TriggerOp {
    /// Greater.
    Gt,
    /// Greater or equal.
    Ge,
    /// Less.
    Lt,
    /// Less or equal.
    Le,
    /// Equal.
    Eq,
    /// Different.
    Ne,
}

/// The types a value is cast to.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    /// `true` or `false`.
    Bool,
    /// A whole number.
    Int,
    /// A real number.
    Real,
    /// A text.
    Str,
    /// A time.
    Time,
    /// A duration.
    Duration,
    /// An address.
    Ip,
    /// A list.
    List,
    /// A map.
    Map,
}

/// What a difference of dates counts.
#[derive(Clone, Copy, Debug)]
pub enum DateUnit {
    /// Seconds.
    Second,
    /// Minutes.
    Minute,
    /// Hours.
    Hour,
    /// Days.
    Day,
    /// Weeks.
    Week,
    /// Months.
    Month,
    /// Years.
    Year,
}

/// How it counts them.
#[derive(Clone, Copy, Debug)]
pub enum DateCount {
    /// "Whole units passed."
    Elapsed,
    /// "Unit boundaries crossed."
    Boundaries,
}

/// A part of a date.
#[derive(Clone, Copy, Debug)]
pub enum DatePart {
    /// The year.
    Year,
    /// The month, from 1.
    Month,
    /// The day of the month, from 1.
    Day,
    /// The hour.
    Hour,
    /// The minute.
    Minute,
    /// The second.
    Second,
    /// "1 is Monday."
    Weekday,
    /// The day of the year, from 1.
    Yearday,
}

/// How a negative number is written.
#[derive(Clone, Copy, Debug)]
pub enum Negative {
    /// With a sign.
    Sign,
    /// As its complement in 32 bits.
    Complement32,
    /// As its complement in 64 bits.
    Complement64,
}

/// The digests.
#[derive(Clone, Copy, Debug)]
pub enum Algorithm {
    /// MD5.
    Md5,
    /// SHA-1.
    Sha1,
    /// SHA-256.
    Sha256,
    /// SHA-512.
    Sha512,
}

/// The character sets a coded text's bytes are read in. It is never open.
#[derive(Clone, Copy, Debug)]
pub enum Charset {
    /// UTF-8.
    Utf8,
    /// UTF-16, the low byte first.
    Utf16Le,
    /// UTF-16, the high byte first.
    Utf16Be,
    /// Latin 1.
    Latin1,
}

impl Word for JoinKind {
    open spec fn word(self) -> Value {
        match self {
            JoinKind::Inner => Value::Str("inner"@),
            JoinKind::Left => Value::Str("left"@),
            JoinKind::Right => Value::Str("right"@),
            JoinKind::Full => Value::Str("full"@),
            JoinKind::Semi => Value::Str("semi"@),
            JoinKind::Anti => Value::Str("anti"@),
        }
    }
}

impl Word for BoxRows {
    open spec fn word(self) -> Value {
        match self {
            BoxRows::Each => Value::Str("each"@),
            BoxRows::Some => Value::Str("some"@),
            BoxRows::Any => Value::Str("any"@),
        }
    }
}

impl Word for Depends {
    open spec fn word(self) -> Value {
        match self {
            Depends::Args => Value::Str("args"@),
            Depends::Group => Value::Str("group"@),
            Depends::Table => Value::Str("table"@),
            Depends::Outside => Value::Str("outside"@),
        }
    }
}

impl Word for Repeats {
    open spec fn word(self) -> Value {
        match self {
            Repeats::Always => Value::Str("always"@),
            Repeats::Run => Value::Str("run"@),
            Repeats::Never => Value::Str("never"@),
        }
    }
}

impl Word for OnFailure {
    open spec fn word(self) -> Value {
        match self {
            OnFailure::Missing => Value::Str("missing"@),
            OnFailure::Drop => Value::Str("drop"@),
            OnFailure::Fail => Value::Str("fail"@),
        }
    }
}

impl Word for Unit {
    open spec fn word(self) -> Value {
        match self {
            Unit::Run => Value::Str("run"@),
            Unit::Row => Value::Str("row"@),
            Unit::Event => Value::Str("event"@),
            Unit::Group => Value::Str("group"@),
        }
    }
}

impl Word for TriggerOp {
    open spec fn word(self) -> Value {
        match self {
            TriggerOp::Gt => Value::Str("gt"@),
            TriggerOp::Ge => Value::Str("ge"@),
            TriggerOp::Lt => Value::Str("lt"@),
            TriggerOp::Le => Value::Str("le"@),
            TriggerOp::Eq => Value::Str("eq"@),
            TriggerOp::Ne => Value::Str("ne"@),
        }
    }
}

impl Word for Kind {
    open spec fn word(self) -> Value {
        match self {
            Kind::Bool => Value::Str("bool"@),
            Kind::Int => Value::Str("int"@),
            Kind::Real => Value::Str("real"@),
            Kind::Str => Value::Str("string"@),
            Kind::Time => Value::Str("time"@),
            Kind::Duration => Value::Str("duration"@),
            Kind::Ip => Value::Str("ip"@),
            Kind::List => Value::Str("list"@),
            Kind::Map => Value::Str("map"@),
        }
    }
}

impl Word for DateUnit {
    open spec fn word(self) -> Value {
        match self {
            DateUnit::Second => Value::Str("second"@),
            DateUnit::Minute => Value::Str("minute"@),
            DateUnit::Hour => Value::Str("hour"@),
            DateUnit::Day => Value::Str("day"@),
            DateUnit::Week => Value::Str("week"@),
            DateUnit::Month => Value::Str("month"@),
            DateUnit::Year => Value::Str("year"@),
        }
    }
}

impl Word for DateCount {
    open spec fn word(self) -> Value {
        match self {
            DateCount::Elapsed => Value::Str("elapsed"@),
            DateCount::Boundaries => Value::Str("boundaries"@),
        }
    }
}

impl Word for DatePart {
    open spec fn word(self) -> Value {
        match self {
            DatePart::Year => Value::Str("year"@),
            DatePart::Month => Value::Str("month"@),
            DatePart::Day => Value::Str("day"@),
            DatePart::Hour => Value::Str("hour"@),
            DatePart::Minute => Value::Str("minute"@),
            DatePart::Second => Value::Str("second"@),
            DatePart::Weekday => Value::Str("weekday"@),
            DatePart::Yearday => Value::Str("yearday"@),
        }
    }
}

impl Word for Negative {
    open spec fn word(self) -> Value {
        match self {
            Negative::Sign => Value::Str("sign"@),
            Negative::Complement32 => Value::Str("complement_32"@),
            Negative::Complement64 => Value::Str("complement_64"@),
        }
    }
}

impl Word for Algorithm {
    open spec fn word(self) -> Value {
        match self {
            Algorithm::Md5 => Value::Str("md5"@),
            Algorithm::Sha1 => Value::Str("sha1"@),
            Algorithm::Sha256 => Value::Str("sha256"@),
            Algorithm::Sha512 => Value::Str("sha512"@),
        }
    }
}

} // verus!
