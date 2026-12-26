//! A search as plain data: what the lowering and the proof of it read, in place
//! of the parser's tree (`read` makes it).
//!
//! It holds no answer about Splunk. What is here is what the text says once its
//! macros are expanded, with the parentheses gone and a chain of one connective in
//! one list. What a word or a number stands for is the lowering's to say.
use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::form::Via;

/// Where the search writes a part, and the macros it comes from.
#[verus_verify]
#[derive(Debug, Clone)]
pub(super) struct At {
    /// The place in the search as it is written.
    pub(super) span: ByteSpan,
    /// The macros, outermost first.
    pub(super) via: Vec<Via>,
}

/// Stages, one after the other.
#[verus_verify]
pub(super) struct Pipeline {
    /// Each of them.
    pub(super) stages: Vec<Stage>,
}

// ---- The terms of a search ----

/// What a search asks for.
#[verus_verify]
pub(super) struct Search {
    /// Its terms as one condition; none where it asks for nothing.
    pub(super) terms: Option<Asked>,
    /// The terms that set the window, `earliest=-1h`, in order.
    pub(super) times: Vec<When>,
}

/// A term that sets the window.
#[verus_verify]
pub(super) struct When {
    /// Where it is.
    pub(super) at: At,
    /// Its word, in small letters.
    pub(super) word: String,
    /// Its value, without quotes.
    pub(super) value: String,
}

/// A condition of `search`.
#[verus_verify]
pub(super) struct Asked {
    /// Where it is, without the parentheses around it.
    pub(super) at: At,
    /// What it asks.
    pub(super) asks: Asks,
}

/// What a condition of `search` asks.
#[verus_verify]
pub(super) enum Asks {
    /// Terms side by side or with `AND`: never one alone.
    All(Vec<Asked>),
    /// Terms with `OR`: never one alone.
    Any(Vec<Asked>),
    /// `NOT`.
    Not(Box<Asked>),
    /// `field=value`.
    Compare(Compare),
    /// `field IN (a, b)`.
    Among(Among),
    /// A word or a phrase, as it is written, quotes and all.
    Word(String),
    /// `TERM(a)` and `CASE(a)`.
    Directive(Directive),
    /// A macro that nobody gave.
    Macro(Called),
    /// `[ … ]`: its pipeline, where it has one.
    Rows(Option<Pipeline>, String),
    /// A term that Splunk takes and no page explains, as it is written.
    Unread(String),
}

/// `field=value`.
#[verus_verify]
pub(super) struct Compare {
    /// The whole term, as it is written.
    pub(super) text: String,
    /// The field, where there is one.
    pub(super) field: Option<String>,
    /// The sign between them, where it is one of the six.
    pub(super) sign: Option<Sign>,
    /// The value, where there is one.
    pub(super) value: Option<Given>,
    /// Whether it is a word that sets the window, where it sets none.
    pub(super) is_time: bool,
}

/// `field IN (…)`.
#[verus_verify]
pub(super) struct Among {
    /// The field, where there is one.
    pub(super) field: Option<String>,
    /// The values; none where a macro stands for the list.
    pub(super) values: Option<Vec<(Given, At)>>,
}

/// A value of a search.
#[verus_verify]
pub(super) enum Given {
    /// A word, a number or a text, as it is written, quotes and all.
    Written(String),
    /// A macro that nobody gave.
    Macro(Called),
    /// A directive, a search or a text with parentheses glued to it, as it is
    /// written.
    Unread(String),
    /// A list, `a=(b, c)`.
    List,
}

/// `TERM(a)` and `CASE(a)`.
#[verus_verify]
pub(super) struct Directive {
    /// Whether it is `TERM`.
    pub(super) is_term: bool,
    /// The whole of it, as it is written.
    pub(super) text: String,
    /// What is between its parentheses, as it is written; none where that has a
    /// macro, a search or a comment in it.
    pub(super) inside: Option<String>,
}

/// The sign of a comparison.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Sign {
    /// `=`, and `==` in an expression.
    Eq,
    /// `!=`, and `<>` in an expression.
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

/// A macro that is called.
#[verus_verify]
pub(super) struct Called {
    /// Its name between backticks, without what it is given.
    pub(super) name: String,
    /// What it is given, as it is written; none without parentheses.
    pub(super) given: Option<String>,
}

// ---- The expressions of `eval` and `where` ----

/// An expression.
#[verus_verify]
pub(super) struct Expr {
    /// Where it is, without the parentheses around it.
    pub(super) at: At,
    /// The same with them.
    pub(super) outer: At,
    /// What it says.
    pub(super) says: Says,
}

/// What an expression says.
#[verus_verify]
pub(super) enum Says {
    /// `a AND b`: never one alone.
    All(Vec<Expr>),
    /// `a OR b`: never one alone.
    Any(Vec<Expr>),
    /// `a XOR b`, where `a` is all that stands before it in its chain.
    Xor(Box<Expr>, Box<Expr>),
    /// `NOT a`.
    Not(Box<Expr>),
    /// `a = b`: the sign as it is written too.
    Compare(Sign, String, Box<Expr>, Box<Expr>),
    /// `a IN (b, c)`.
    Among(Box<Expr>, Vec<Expr>),
    /// `a LIKE b`.
    Like(Box<Expr>, Box<Expr>),
    /// `a + b . c`: the first, and each other with the join before it.
    Chain(Box<Expr>, Vec<(Join, Expr)>),
    /// `-a`.
    Minus(Box<Expr>),
    /// `+a`.
    Plus(Box<Expr>),
    /// `f(a, b)`: the function in small letters.
    Call(String, Vec<Expr>),
    /// A name without quotes, `true` and `false` too, points and all.
    Name(String),
    /// `'a name'`, without its quotes.
    Field(String),
    /// A number, as it is written.
    Number(String),
    /// `"a text"`, as what it holds.
    Text(String),
    /// A macro that nobody gave.
    Macro(Called),
    /// One that no module says: what its box is called, and what it reads.
    Unread(String, Vec<Read>),
}

/// What stands between two values of a chain.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Join {
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `.`.
    Point,
    /// `*`.
    Times,
    /// `/`.
    Over,
    /// `%`.
    Modulo,
}

/// What a part of an expression reads, for the arguments of its box.
#[verus_verify]
pub(super) enum Read {
    /// A name without quotes.
    Name(String),
    /// A name between single quotes, without them.
    Field(String),
    /// A text or a number.
    Text(String),
}

// ---- The stages ----

/// A stage.
#[verus_verify]
pub(super) struct Stage {
    /// Where it is.
    pub(super) at: At,
    /// Its command, in small letters.
    pub(super) name: String,
    /// What a box of it is given: an option's name with its value, or a text.
    pub(super) given: Vec<(Option<String>, String)>,
    /// Its options, wherever they stand in it.
    pub(super) options: Vec<Opt>,
    /// Whether a connective stands anywhere in it.
    pub(super) joins: bool,
    /// What it does.
    pub(super) does: Does,
}

/// An option, `name=value`.
#[verus_verify]
pub(super) struct Opt {
    /// Its name, in small letters.
    pub(super) name: String,
    /// Its value, without quotes.
    pub(super) value: String,
    /// Whether a connective stands in it.
    pub(super) joins: bool,
}

/// What a stage does.
#[verus_verify]
pub(super) enum Does {
    /// `search`, written or not.
    Search(Option<Search>),
    /// A macro that nobody gave.
    Macro(Called),
    /// `where`.
    Where(Option<Expr>),
    // Agent A: a variant for each command of `stages.rs` and `statistics.rs`.
    /// One that no module says, or whose text has not the shape of its command.
    Unread,
}
