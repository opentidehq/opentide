//! What a query says, as plain data, for the lowering to the detection MIR
//! (`opentide-lower`): no parentheses, one list for a chain of one connective, and each
//! name, text and pattern read once.
//!
//! It holds no answer about ES|QL. A type, a constant's value and what a name stands for
//! are the reader's of these values to find.

use opentide_core::ByteSpan;
use vstd::prelude::*;

/// How many expressions may be in each other. What is deeper is [`Says::Deep`], so that a
/// reader of the parts may call itself for each one.
pub const DEEPEST: usize = 32;

/// A query: what it gives, and what it sets first.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query {
    /// The commands of the query itself.
    pub main: Pipeline,
    /// Each `SET …;` before it.
    pub settings: Vec<ByteSpan>,
    /// Whether a `LIMIT` without a `BY` is anywhere in it: in a branch or a subquery too.
    pub is_limited: bool,
}

/// Commands, each reading the rows of the one before.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pipeline {
    /// Where the query writes it, a subquery and a branch with their parentheses.
    pub at: ByteSpan,
    /// Its commands, in order.
    pub steps: Vec<Step>,
}

/// A command.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it does.
    pub does: Does,
    /// Each name and name pattern that it writes, at any depth, as [`Pattern::name`] has
    /// it; one with a parameter is left out.
    pub names: Vec<String>,
}

/// What a command does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Does {
    /// `FROM a, (FROM b) METADATA _id`, and `TS`.
    From(Source),
    /// `ROW a = 1`.
    Row(Vec<Field>),
    /// `WHERE a == 1`.
    Where(Expr),
    /// `EVAL a = 1`.
    Eval(Vec<Field>),
    /// `KEEP a, b*`.
    Keep(Vec<Pattern>),
    /// `DROP a, b*`.
    Drop(Vec<Pattern>),
    /// `RENAME a AS b, c = d`: the old name and the new one of each.
    Rename(Vec<(String, String)>),
    /// `SORT a DESC NULLS LAST`.
    Sort(Vec<Key>),
    /// `LIMIT 10 BY a`: how many, and of what each.
    Limit(Expr, Vec<Expr>),
    /// `STATS n = COUNT(*) WHERE a BY b`, and `INLINE STATS`.
    Stats(Stats),
    /// `MV_EXPAND a`.
    Expand(String),
    /// `GROK a "…"`: what it reads, and its pattern.
    Grok(Expr, String),
    /// `FORK (…) (…)`.
    Fork(Vec<Pipeline>),
    /// `LOOKUP JOIN t ON a, b`: the index as the query writes it, and the columns.
    Lookup(String, Vec<String>),
    /// `DEDUP`.
    Dedup,
    /// Any other command, and one of those above in a form that they do not hold: a name
    /// with a parameter, two patterns of `GROK`, a condition after `ON`.
    Other(Other),
}

/// The rows a query starts from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    /// The indices it names, each as it is written; a text of several as several.
    pub indices: Vec<String>,
    /// Whether it is `TS`.
    pub is_series: bool,
    /// The fields after `METADATA`.
    pub metadata: Vec<String>,
    /// The subqueries among the indices.
    pub subqueries: Vec<Pipeline>,
}

/// A field of `ROW`, `EVAL` or `STATS`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    /// Where the query writes all of it.
    pub at: ByteSpan,
    /// The column it makes: the name before the `=`, the column it is, or else the text of
    /// the whole field.
    pub name: String,
    /// Its value.
    pub value: Expr,
    /// The condition after `WHERE`, for an aggregate.
    pub only: Option<Expr>,
}

/// `STATS` or `INLINE STATS`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stats {
    /// Whether it is `INLINE STATS`.
    pub is_inline: bool,
    /// What it computes.
    pub gives: Vec<Field>,
    /// What stands after `BY`.
    pub by: Vec<Field>,
}

/// A name pattern of `KEEP` or `DROP`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern {
    /// The whole name, its backquotes read, with its stars.
    pub name: String,
    /// The texts between its stars: one for a name without any. A `*` in backquotes is a
    /// character.
    pub pieces: Vec<String>,
}

/// A key of `SORT`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Key {
    /// What it sorts by.
    pub by: Expr,
    /// Whether it says `DESC`.
    pub is_descending: bool,
    /// Whether it says `NULLS FIRST`, or `NULLS LAST`.
    pub nulls_first: Option<bool>,
}

/// A command that is read only as far as a box of it needs.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Other {
    /// Its name in the catalogue, in lower case.
    pub name: String,
    /// Each part of it, in order, but for its options.
    pub parts: Vec<Given>,
    /// The columns that it sets, where the text says which.
    pub sets: Option<Vec<String>>,
}

/// A part of a command.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Given {
    /// A value that it reads.
    Value(Expr),
    /// Anything else.
    Text(ByteSpan),
}

/// An expression.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    /// Where the query writes it, without the parentheses and each `+` around it.
    pub at: ByteSpan,
    /// The same with them.
    pub outer: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What an expression says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `null`.
    Null,
    /// `true`, `false`.
    Bool(bool),
    /// A number, as it is written.
    Number(String),
    /// A string; none for one with an escape that Elasticsearch refuses.
    Text(Option<String>),
    /// `5 minutes`: the number and the unit, as they are written.
    Interval(String, String),
    /// `[1, -2]`: each, and whether a `-` stands before it.
    List(Vec<(bool, Expr)>),
    /// A column, its backquotes read; none for a name with a parameter.
    Name(Option<String>),
    /// `-a`.
    Minus(Box<Expr>),
    /// `a + b - c`, `a * b / c`: the first, and each other with the sign before it.
    Chain(Box<Expr>, Vec<(Sign, Expr)>),
    /// `a::integer`: the type, without its backquotes and in lower case.
    Cast(Box<Expr>, String),
    /// `f(a, b)`.
    Call(Call),
    /// `a AND b`: one list for a chain of them, whatever its parentheses.
    All(Vec<Expr>),
    /// `a OR b`, the same.
    Any(Vec<Expr>),
    /// `NOT a`.
    Not(Box<Expr>),
    /// `a == b`.
    Compare(Compare, Box<Expr>, Box<Expr>),
    /// `a IN (b, c)`, and with `true` `a NOT IN (b, c)`.
    In(Box<Expr>, bool, Vec<Expr>),
    /// `a IN (FROM b)`, the same.
    InQuery(Box<Expr>, bool, Box<Pipeline>),
    /// `(a, b) IN ((1, 2))`, the same: what stands before the `IN`.
    InTuples(Vec<Expr>, bool),
    /// `a IS NULL`, and with `true` `a IS NOT NULL`.
    IsNull(Box<Expr>, bool),
    /// `a LIKE "b*"`, `a NOT RLIKE ("b.*", "c")`.
    Like(Like),
    /// `a : "b"`.
    Match(Box<Expr>, Box<Expr>),
    /// `?a`.
    Parameter,
    /// An expression that is in more than [`DEEPEST`] others.
    Deep,
    /// One that lacks a part, which no query that parses has.
    Broken,
}

/// A sign between two values.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `*`.
    Times,
    /// `/`.
    Over,
    /// `%`.
    Modulo,
}

/// The operator of a comparison.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compare {
    /// `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// A call.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    /// The name that the catalogue has for the function, or the one written, in lower case,
    /// where it has none.
    pub name: String,
    /// What the catalogue says that it is.
    pub kind: Kind,
    /// What it is given, in order.
    pub args: Vec<Argument>,
}

/// What a function is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// One of the values of a row.
    Scalar,
    /// One of the rows of a group.
    Aggregate,
    /// One that the catalogue does not have.
    Unknown,
}

/// An argument.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Argument {
    /// A value.
    Of(Expr),
    /// `*`.
    Star(ByteSpan),
    /// `{"a": 1}`.
    Options(ByteSpan),
}

/// `LIKE` or `RLIKE`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Like {
    /// What it reads.
    pub of: Box<Expr>,
    /// Whether `NOT` stands before it.
    pub is_not: bool,
    /// Whether it is `RLIKE`.
    pub is_regex: bool,
    /// Its patterns.
    pub patterns: Vec<Expr>,
}

// ---- What the lowering still asks of the tree itself: to go with it

/// The value of a string literal; `None` at an invalid escape.
#[must_use]
pub fn string_value(raw: &str) -> Option<String> {
    crate::check::string_value(raw)
}

/// A dotted name with its backquotes read; `None` for one with a parameter.
#[must_use]
pub fn name(node: &crate::SyntaxNode, source: &str) -> Option<String> {
    crate::columns::qualified_of(node, source)
}

/// The columns a `DISSECT` pattern sets.
#[must_use]
pub fn dissect_keys(pattern: &str) -> Option<Vec<String>> {
    crate::columns::dissect_keys(pattern)
}

/// The columns a `GROK` pattern sets.
#[must_use]
pub fn grok_names(pattern: &str) -> Option<Vec<String>> {
    crate::columns::grok_names(pattern)
}
