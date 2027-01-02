//! A hunt as plain data: where its rows come from, and what each command makes of them.
//!
//! The lowering is made from it and its meaning is defined over it, as a filter's is over
//! [`reading`](crate::reading). What only spells the same thing is one here: the names of
//! a function, a method and a call, the parentheses. What a name stands for is said where
//! it stands: a field of the event ([`Says::Field`](crate::reading::Says::Field)), or a
//! column that a command made ([`Says::Column`](crate::reading::Says::Column)).

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::reading::Part;

mod calls;
mod combine;
mod context;
#[cfg(verus_keep_ghost)]
mod kinds;
#[cfg(verus_keep_ghost)]
pub(crate) use kinds::around_of;
mod read;
#[doc(hidden)]
pub mod seen_to;
#[cfg(test)]
mod tests;

pub(crate) use context::Cx;
pub use read::read;

/// A query: its rows, and what its commands make of them in turn.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hunt {
    /// Where it is written.
    pub at: ByteSpan,
    /// Where its rows come from.
    pub start: Start,
    /// Its commands.
    pub stages: Vec<Stage>,
    /// Whether a `nolimit` is in it, also in a part that is not said.
    pub unlimited: bool,
}

/// Where the rows of a query come from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Start {
    /// The events that meet its initial filter; every event with none.
    Events(Option<Part>, Vec<Within>),
    /// `dataset 'name'`: a table of the tenant, where it is written, and the columns that
    /// the query reads of it.
    Table(String, ByteSpan, Vec<String>),
    /// `join (…), (…) on x`.
    Join(Join),
    /// `union (…), (…)`: where it is written, and its queries.
    Union(ByteSpan, Vec<Branch>),
    /// One that a module does not say.
    Unread(Unread, ByteSpan),
}

/// A subquery of a filter: the query, and the column whose values it gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Within {
    /// The query.
    pub hunt: Hunt,
    /// The column.
    pub column: String,
    /// Whether it holds times, which are then the numbers they are.
    pub counted: bool,
}

/// A command.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stage {
    /// Where it is written.
    pub at: ByteSpan,
    /// What its expressions read of the whole table (`overall_sum(x)`), each under a
    /// column of its own.
    pub windows: Vec<Window>,
    /// The subqueries of its expressions.
    pub within: Vec<Within>,
    /// What it does.
    pub does: Does,
}

/// What a command does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Does {
    /// `filter x`: the rows that meet it.
    Filter(Part),
    /// `columns a, b = x`: these columns and no others.
    Columns(Vec<Set>),
    /// `let a = x`: these columns beside the others. The names in the second are arrays
    /// that make a row of each element (`expand`).
    Let(Vec<Set>, Vec<String>),
    /// `group a = count() by b`.
    Group(Group),
    /// `top 10 count() by a`.
    Top(Top),
    /// `sort a, -b`: each key, and whether it descends.
    Sort(Vec<(Part, bool)>),
    /// `limit 5`; `None` where it writes no number.
    Limit(Option<u32>),
    /// `nolimit`.
    Unlimited,
    /// `parse "…" from x`: the text, and the parts of the format.
    Parse(Part, Vec<Piece>),
    /// `lookup a from table by b`.
    Lookup(Lookup),
    /// `savelookup 'name'`.
    Save(String),
    /// One that a module does not say.
    Unread(Unread),
}

/// A command that a module does not say.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unread {
    /// The name of its box.
    pub name: &'static str,
    /// Whether it is SentinelOne that keeps what it does to itself.
    pub closed: bool,
}

/// A column that a command sets.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Set {
    /// Its name.
    pub name: String,
    /// Its value.
    pub value: Part,
}

/// An aggregate over the whole table, or over the rows up to each.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Window {
    /// The column that the command reads it by.
    pub column: String,
    /// The function as it is named, for the box of one that is not said.
    pub name: String,
    /// What it gives.
    pub gives: Whole,
    /// Of what; `None` for a count of the rows.
    pub of: Option<Part>,
    /// Whether it is of the rows up to each (`running_sum`).
    pub so_far: bool,
}

/// What an aggregate over the table gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Whole {
    /// The number of the rows.
    Count,
    /// The sum.
    Sum,
    /// The least.
    Min,
    /// The greatest.
    Max,
    /// The mean.
    Mean,
}

/// `group`: a row of each key.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Group {
    /// The keys.
    pub by: Vec<Set>,
    /// The aggregates that its assignments read, each under a column of its own: the
    /// assignment's, where the aggregate is all of it.
    pub aggs: Vec<Agg>,
    /// The assignments that are more than an aggregate, which read those columns.
    pub after: Vec<Set>,
    /// The names of its columns, in the order written.
    pub names: Vec<String>,
}

/// An aggregate of the rows of a group.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Agg {
    /// Where it is written.
    pub at: ByteSpan,
    /// The column that holds it.
    pub column: String,
    /// What it gives.
    pub gives: Gives,
    /// The conditions of its rows: `count(x)`'s, and those of its `where`.
    pub when: Vec<Part>,
}

/// What an aggregate of a group gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Gives {
    /// `count()`: the number of the rows.
    Count,
    /// `sum(x)`.
    Sum(Part),
    /// `avg(x)`.
    Mean(Part),
    /// `min(x)`.
    Min(Part),
    /// `max(x)`.
    Max(Part),
    /// `pct(95, x)`, `p95(x)`, `median(x)`: the digits of the percentage as written.
    Percentile(Part, String),
    /// `stddev(x)`.
    Deviation(Part),
    /// `estimate_distinct(x)`.
    Distinct(Part),
    /// `array_agg(x)`, and with the most values it gives.
    List(Part, Option<u32>),
    /// `array_agg_distinct(x)`, and with the most values it gives.
    Set(Part, Option<u32>),
    /// `any(x)`: a value that the engine picks.
    Any(Part),
    /// `any_true(x)`: whether a row meets it.
    AnyTrue(Part),
    /// `all_true(x)`: whether every row meets it.
    AllTrue(Part),
    /// `first(x)`: the value of the first row in the order of the table.
    First(Part),
    /// `last(x)`: of the last.
    Last(Part),
    /// `oldest(x)`: the value of the oldest event.
    Oldest(Part),
    /// `newest(x)`: of the newest.
    Newest(Part),
    /// `min_by(x, y)`: the value of the row with the least `y`.
    MinBy(Part, Part),
    /// `max_by(x, y)`: of the row with the greatest.
    MaxBy(Part, Part),
    /// One that is not given what it takes, or is called on a value (`x.sum()`): its
    /// name, which no module says.
    Unread(String),
}

/// `top 10 count() by a`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Top {
    /// How many groups it keeps.
    pub n: u32,
    /// The keys.
    pub by: Vec<Set>,
    /// What the groups are ranked by.
    pub score: Agg,
    /// Whether the score is an estimate: a count or a sum.
    pub estimated: bool,
    /// The names of its columns.
    pub names: Vec<String>,
}

/// A part of a format of `parse`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    /// A text of the format, which is a regular expression.
    Text(String),
    /// `$name$`: the column that takes it, and what it may be.
    Column(String, Flag),
}

/// What a column of a format takes.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Flag {
    /// `$name$`, of which no page says what it takes.
    Unsaid,
    /// `$name=digits$`.
    Digits,
    /// `$name=identifier$`.
    Identifier,
    /// `$name{regex=…}$`.
    Regex(String),
}

/// `lookup a, b from table by c = x`: columns of the first row of a table that matches.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lookup {
    /// The table.
    pub table: String,
    /// The columns taken: each of the table's, and the name it gets.
    pub taken: Vec<(String, String)>,
    /// What a row of the table has to match.
    pub by: Vec<Key>,
}

/// A key of a `lookup`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Key {
    /// The column of the table.
    pub column: String,
    /// How it is compared.
    pub how: How,
    /// With what.
    pub value: Part,
}

/// How a key of a `lookup` is compared.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum How {
    /// `=`.
    Exact,
    /// `=:anycase`.
    Anycase,
    /// `=:wildcard`: the column has the pattern.
    Wildcard,
    /// `=:cidr`: the column has the network.
    Cidr,
}

/// A query of a `join` or a `union`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Branch {
    /// The query.
    pub hunt: Hunt,
    /// The columns it gives: the one it has, the name that stands for it in the result,
    /// and what it holds.
    pub columns: Vec<Given>,
}

/// A column that a query of a `join` or a `union` gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Given {
    /// The column that it has in its query.
    pub from: String,
    /// The name that it has after.
    pub name: String,
    /// Whether it is a time that the result has as the number it is, since the column of
    /// that name of another query is none.
    pub counted: bool,
}

/// `join (…), (…) on x`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Join {
    /// Where it is written.
    pub at: ByteSpan,
    /// Which rows without a match stay.
    pub keeps: Keeps,
    /// Whether a row takes every match (`sql`) or the first. Without keys it takes the first.
    pub every: bool,
    /// Its queries.
    pub queries: Vec<Branch>,
    /// The keys of each query, by the names its columns have after: as many of each.
    pub on: Vec<Vec<String>>,
}

/// The rows without a match that a `join` keeps.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Keeps {
    /// `inner`: none.
    None,
    /// `left`: those of the first query.
    Left,
    /// `outer`: those of each.
    Both,
}
