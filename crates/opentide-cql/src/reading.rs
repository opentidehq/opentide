//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): its
//! stages, and the filters and expressions in them, as plain values that a proof can follow.
//!
//! Names, texts and patterns are read once, without their quotes. A number stays as the query
//! writes it, as do the pattern and the flags of a regular expression.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use vstd::prelude::*;

/// How many stages, filters and expressions may be in each other. What is deeper is `Deep`, so
/// that a reader of the parts may call itself for each one.
pub const DEEPEST: usize = 64;

/// The stages of a query, of a branch or of a `{ … }`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Pipeline {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// The stages, in their order.
    pub steps: Vec<Step>,
}

/// A stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Step {
    /// Where the query writes it, its parentheses too where it is a filter.
    pub at: ByteSpan,
    /// What it does.
    pub is: Stage,
    /// Whether a search that names no field is anywhere in it: free text, or `wildcard()`
    /// without `field`. What the saved searches it calls have is not said here.
    pub searches: bool,
    /// Whether an expression in it may have a named group, which adds a column.
    pub groups: bool,
    /// The saved searches it calls, by where each call starts.
    pub calls: Vec<usize>,
}

/// What a stage does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Stage {
    /// A filter.
    Filter(Filter),
    /// `f()`.
    Call(Call),
    /// `!f()`: the call, which says that it is negated.
    Not(Call),
    /// `field =~ f()`, `field =~ !f()`.
    Into(Arg, Called),
    /// `[f(), g()]`.
    Stats(Vec<Arg>),
    /// `case { … ; … }`: the branches.
    Case(Vec<Pipeline>),
    /// `field match { … => … ; … }`.
    Match(Arg, Vec<Matched>),
    /// `field := value`.
    Assign(Assignment),
    /// `$name(…)`: the text it stands for is found by where the call starts.
    Saved,
    /// `field <=> other`: the two names.
    Link(String, String),
    /// A stage that is in [`DEEPEST`] other parts.
    Deep,
    /// A stage that lacks a part, which no query that parses has.
    Broken,
}

/// What stands behind `=~` or in the guard of a branch.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Called {
    /// `f()`.
    Plain(Call),
    /// `!f()`, and where the `!` begins it.
    Not(ByteSpan, Call),
    /// No call, which no query that parses has.
    Broken,
}

/// A branch of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Matched {
    /// Where the guard is.
    pub at: ByteSpan,
    /// Which values take it.
    pub guard: Guard,
    /// Its stages.
    pub body: Pipeline,
}

/// Which values take a branch of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Guard {
    /// `*`, `true` or `false`: every value that is left, also none.
    Rest,
    /// A pattern, without its quotes.
    Pattern(String),
    /// A regular expression.
    Regex(Regex),
    /// A function.
    Call(Called),
    /// `?name`.
    Parameter(Parameter),
    /// None, which no query that parses has.
    Broken,
}

/// `field := value`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Assignment {
    /// The field: a [`Expr`] that is a name or a text.
    pub field: Box<Arg>,
    /// Its value.
    pub value: Box<Expr>,
}

/// A filter, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Filter {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it asks.
    pub is: Asks,
}

/// What a filter asks.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Asks {
    /// `a and b`, `a b`: one list for a chain, whatever its parentheses. None of its parts is
    /// an `And`.
    And(Vec<Filter>),
    /// `a or b`, the same.
    Or(Vec<Filter>),
    /// `not a`, `!a`.
    Not(Box<Filter>),
    /// `field = value`.
    Field(Compared),
    /// A search that names no field.
    Free(Operand),
    /// `true`, `false`.
    Bool(bool),
    /// A filter that is in [`DEEPEST`] other parts.
    Deep,
    /// A filter that lacks a part, which no query that parses has.
    Broken,
}

/// `field = value`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Compared {
    /// The field; none where a regular expression or a parameter stands in its place.
    pub field: Option<String>,
    /// Where the field is.
    pub field_at: ByteSpan,
    /// How it is compared.
    pub sign: Sign,
    /// The value.
    pub value: Operand,
    /// Where the value is.
    pub value_at: ByteSpan,
}

/// How a filter compares.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `=`.
    Eq,
    /// `!=`.
    Ne,
    /// `like`.
    Like,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// The value of a filter.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Operand {
    /// A pattern, without its quotes.
    Text(String),
    /// `/pattern/flags`.
    Regex(Regex),
    /// `?name`.
    Parameter(Parameter),
}

/// `/pattern/flags`, both as the query writes them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Regex {
    /// What is between the slashes.
    pub pattern: String,
    /// What follows them.
    pub flags: String,
}

/// `?name`, `?{name=default}`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Parameter {
    /// Its default, without its quotes.
    pub default: Option<String>,
}

/// An expression, and where it is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it is.
    pub is: Kind,
}

/// What an expression is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    /// `"a"`: without its quotes.
    Text(String),
    /// `5`, `1.5`: as the query writes it.
    Number(String),
    /// `true`, `false`: which, and as the query writes it.
    Bool(bool, String),
    /// A field, or a pattern that stands in the place of one.
    Name(String),
    /// `(a)`.
    Paren(Box<Arg>),
    /// `-5`: a number with its sign, as the query writes it.
    Signed(String),
    /// `-a`.
    Minus(Box<Expr>),
    /// `!a`.
    Not(Box<Expr>),
    /// `a + b - c`: the parts, and the operators between them.
    Binary(Vec<Expr>, Vec<Operator>),
    /// A call.
    Call(Call),
    /// `?name`.
    Parameter(Parameter),
    /// `[a, b]`.
    Array(Vec<Arg>),
    /// `{ … }`; none for `{}`.
    Subquery(Option<Pipeline>),
    /// `name: { … }`.
    Named(String, Option<Pipeline>),
    /// An expression that is in [`DEEPEST`] other parts.
    Deep,
    /// An expression that lacks a part, which no query that parses has.
    Broken,
}

/// An operator of an expression.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operator {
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
    /// `<=>`.
    Link,
    /// `+`.
    Add,
    /// `-`.
    Subtract,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
    /// `%`.
    Modulo,
}

/// A value given to a parameter, or an element of an array.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Arg {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it is.
    pub is: Given,
}

/// What a value is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Given {
    /// An expression.
    Expr(Expr),
    /// A bare word behind `name=`: as the query writes it, and without its quotes.
    Word(String, String),
    /// `{ … } include: [a, b]`: the expression, and each attribute with its name as written.
    With(Expr, Vec<(String, Expr)>),
    /// `field := value`.
    Assign(Assignment),
}

/// A call, with what the catalogue says of its function.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    /// Where the query writes it, without a `!`.
    pub at: ByteSpan,
    /// The catalogue's name, or the one written.
    pub name: String,
    /// Whether the catalogue has the function.
    pub known: bool,
    /// Each value with the name of its parameter: the catalogue's, or the one written.
    pub args: Vec<(String, Arg)>,
    /// Whether an argument fits no parameter of the catalogue's.
    pub stray: bool,
    /// Whether a `!` stands before it.
    pub negated: bool,
}
