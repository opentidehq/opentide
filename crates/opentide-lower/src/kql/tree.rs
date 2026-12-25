//! A query as plain data, each name with what it stands for: what the lowering
//! and the proof of it read, in place of the parser's tree (`read` makes it).
//!
//! It holds no answer about KQL: what is here is what the text says, with the
//! parentheses gone, the chains of one connective in one list, and each name
//! bound where Kusto binds it. A name may still be a column: only the rows it is
//! read in say so, and a column comes first.
use std::rc::Rc;

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::types::Type;
use crate::form::Constant;

/// A query: its definitions, and the last of its tables, whose rows it gives.
pub(super) struct Query {
    /// What it gives. It is dropped before `lets`, which has to be the last to
    /// hold them.
    pub(super) body: Tabular,
    /// Every `let`, those in functions too, each after the ones it reads.
    pub(super) lets: Lets,
    /// The queries before the last.
    pub(super) before: Vec<ByteSpan>,
}

/// The `let`s of a query. They go one by one, the last first: a chain of ten
/// thousand, each held by the next, would run out of stack.
#[derive(Default)]
pub(super) struct Lets(pub(super) Vec<Rc<Let>>);

impl Drop for Lets {
    fn drop(&mut self) {
        while self.0.pop().is_some() {}
    }
}

/// A name that the query gives to something.
#[verus_verify]
pub(super) struct Let {
    /// The name.
    pub(super) name: String,
    /// Where the query writes it, `let` and all.
    pub(super) at: ByteSpan,
    /// In how many calls of the query's functions it stands.
    pub(super) depth: usize,
    /// What it stands for.
    pub(super) of: Of,
}

/// What a `let` stands for.
#[verus_verify]
pub(super) enum Of {
    /// A value.
    Value(Expr),
    /// A table.
    Table(Tabular),
    /// A function.
    Function(Function),
    /// A parameter of the query without a default, of a type: nobody gives it.
    Unset(Type),
}

/// A function that the query defines. Its own `let`s are bound in its body.
#[verus_verify]
pub(super) struct Function {
    /// What it takes, in order.
    pub(super) takes: Vec<Parameter>,
    /// What it gives.
    pub(super) body: Body,
}

/// The body of a function.
#[verus_verify]
pub(super) enum Body {
    /// A value, or a name of a table that parses as one.
    Value(Expr),
    /// A table, or a value that parses as one.
    Table(Tabular),
    /// Nothing that a call gives.
    Nothing,
}

/// A parameter of a function.
#[verus_verify]
pub(super) struct Parameter {
    /// Its name.
    pub(super) name: String,
    /// The number by which its body names it ([`Stands::Given`]).
    pub(super) number: usize,
    /// The type it is declared with; none that says nothing.
    pub(super) ty: Option<Type>,
    /// Whether it is a table.
    pub(super) is_table: bool,
    /// Its value where a call gives none.
    pub(super) default: Option<Expr>,
    /// Whether the function names it after its list of them.
    pub(super) is_read: bool,
}

/// What a name stands for where no column of the rows it is read in has it.
#[verus_verify]
pub(super) enum Stands {
    /// Nothing the query defines: a table, a function or a column of the
    /// workspace.
    Nothing,
    /// A `let`.
    Let(Rc<Let>),
    /// A parameter of a function, or the rows that an `as` names, by its number.
    Given(usize),
}

/// A name.
#[verus_verify]
pub(super) struct Name {
    /// The name.
    pub(super) name: String,
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// What it stands for.
    pub(super) stands: Stands,
}

/// An expression.
#[verus_verify]
pub(super) struct Expr {
    /// Where the query writes it, without the parentheses around it.
    pub(super) at: ByteSpan,
    /// The same with them.
    pub(super) outer: ByteSpan,
    /// What it says.
    pub(super) says: Says,
}

/// What an expression says.
#[verus_verify]
pub(super) enum Says {
    /// `a and b and c`, whatever the parentheses between them.
    All(Vec<Expr>),
    /// `a or b or c`, the same.
    Any(Vec<Expr>),
    /// `not(a)`.
    Not(Box<Expr>),
    /// `a == b`, `a has b`: the operator as it is written, and its two sides.
    Compare(String, Box<Expr>, Box<Expr>),
    /// `a in (…)`, `a has_any (…)`: the operator as it is written.
    Among(String, Box<Expr>, Set),
    /// `a between (b .. c)`: the operator as it is written.
    Between(String, Box<Expr>, Box<Expr>, Box<Expr>),
    /// `a + b - c`, `a * b / c`: the first, and each other with the sign before it.
    Chain(Box<Expr>, Vec<(Sign, Expr)>),
    /// `-a`.
    Minus(Box<Expr>),
    /// `+a`.
    Plus(Box<Expr>),
    /// `a.b`.
    Member(Box<Expr>, String),
    /// `$left.a` or `$right.a`: whether it is of the left, and the column.
    Side(bool, String),
    /// `a[b]`.
    Index(Box<Expr>, Box<Expr>),
    /// `f(a, b)`.
    Call(Call),
    /// `toscalar(…)`.
    Scalar(Box<Tabular>),
    /// A name.
    Name(Name),
    /// A literal: its value and type, and the text a column it names would have.
    Literal(Constant, Type, String),
    /// `*`.
    Star,
    /// One that no module says, by what a box of it is called.
    Unread(String),
}

/// A sign between two values.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Sign {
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

/// What `in` and its like look in.
#[verus_verify]
pub(super) enum Set {
    /// Values, of which a name may be a table.
    Listed(Vec<Expr>),
    /// What the grammar reads as a table, which a name or a call may be.
    Table(Box<Tabular>),
}

/// A call.
#[verus_verify]
pub(super) struct Call {
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// The function.
    pub(super) name: String,
    /// What its name stands for.
    pub(super) stands: Stands,
    /// What it is given, in order.
    pub(super) args: Vec<Argument>,
}

/// An argument.
#[verus_verify]
pub(super) enum Argument {
    /// A value.
    Of(Expr),
    /// `a = 1`: its name and its value, and where it is written.
    Named(String, Option<Expr>, ByteSpan),
    /// `*`.
    Star(ByteSpan),
    /// A table, or a column with a type: nothing a value is.
    Other(ByteSpan),
}

/// A pipeline.
#[verus_verify]
pub(super) struct Tabular {
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// The table it begins with.
    pub(super) source: Box<Source>,
    /// What it makes of that, in order.
    pub(super) stages: Vec<Stage>,
}

/// The beginning of a pipeline.
#[verus_verify]
pub(super) struct Source {
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// What it is.
    pub(super) is: Primary,
}

/// What a pipeline begins with.
#[verus_verify]
pub(super) enum Primary {
    /// A name.
    Named(Name),
    /// `workspace("w").T`, `T*`: a table by its whole name, with the name it has
    /// in its own place.
    Elsewhere(String, String),
    /// `(…)`.
    Of(Tabular),
    /// `print …`.
    Print(Vec<Item>),
    /// `union …`.
    Union(Union),
    /// `datatable (…) […]`: its columns, and its values one after the other.
    Written(Vec<(String, Type)>, Vec<Expr>),
    /// `externaldata (…) […]`: its columns, and its files.
    External(Vec<(String, Type)>, Vec<Expr>),
    /// `range a from b to c step d`.
    Points(String, Box<Expr>, Box<Expr>, Box<Expr>),
    /// A call that may give a table.
    Call(Call),
    /// `materialize(…)`.
    Once(Tabular),
    /// `search …` or `find …`.
    Search(Search),
    /// A value, or the name of a table in parentheses.
    Value(Expr),
    /// `print` of a function with several columns.
    PrintsSeveral,
    /// One that no module says, by what a box of it is called.
    Unread(String),
}

/// `union`.
#[verus_verify]
pub(super) struct Union {
    /// `kind=inner`.
    pub(super) inner: bool,
    /// The column that says which leg a row is of.
    pub(super) tag: Option<String>,
    /// The tables.
    pub(super) legs: Vec<Leg>,
}

/// A table of a `union`.
#[verus_verify]
pub(super) struct Leg {
    /// Its table.
    pub(super) of: Source,
    /// What `withsource` calls it, where that is not its number.
    pub(super) called: Option<String>,
}

/// `search` and `find` at the beginning of a pipeline.
#[verus_verify]
pub(super) struct Search {
    /// Whether it is `find`.
    pub(super) finds: bool,
    /// The tables it is of, each as it is written and by the name it has in its
    /// own place; none for all.
    pub(super) tables: Vec<(String, Name)>,
    /// `kind=case_sensitive`.
    pub(super) exact: bool,
    /// The column that says which table a row is of, where the query names one.
    pub(super) tag: Option<String>,
    /// Whether something may read which table a row is of.
    pub(super) tagged: bool,
    /// What it looks for.
    pub(super) asks: Option<Expr>,
    /// The columns it gives, with the type each is given: none for all.
    pub(super) gives: Option<Vec<(String, Type)>>,
}

/// A stage.
#[verus_verify]
pub(super) struct Stage {
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// What it does.
    pub(super) is: Does,
}

/// What a stage does.
#[verus_verify]
pub(super) enum Does {
    /// `where` and `filter`.
    Where(Option<Expr>),
    /// `extend`, and `serialize` with columns.
    Extend(Vec<Item>),
    /// `serialize` alone.
    Serialize,
    /// `project`.
    Project(Vec<Item>),
    /// `project-away` and, where it says so, `project-keep`.
    Fewer(bool, Vec<Column>),
    /// `project-reorder`.
    Reorder,
    /// `project-rename`: each new name with the old.
    Rename(Vec<(String, String)>),
    /// `count`, with the name of its column.
    Count(String),
    /// `distinct`: whether it has a `*`, and the rest.
    Distinct(bool, Vec<Item>),
    /// `take`, `limit` and `sample`, by the word it is written with.
    Take(String, Option<Expr>),
    /// `top`.
    Top(Option<Expr>, Option<Sort>),
    /// `sort` and `order`.
    Sort(Vec<Sort>),
    /// `sample-distinct`.
    SampleDistinct(Option<Expr>, Option<Expr>),
    /// `render`.
    Render,
    /// `as`, with the name, and its number where something after it reads it.
    As(String, Option<usize>),
    /// `union`.
    Union(Union),
    /// `summarize`: its aggregates and its keys.
    Summarize(Vec<Item>, Vec<Item>),
    /// `join` and `lookup`.
    Join(Join),
    /// `mv-expand`.
    Expand(Expand),
    /// `mv-apply`: its lists, its pipeline, and the names in that.
    Apply(Expand, Vec<Stage>, Vec<Name>),
    /// `parse` and `parse-where`.
    Parse(Parse),
    /// `parse-kv`: the columns it gives.
    ParseKv(Vec<(String, Type)>),
    /// `search`: whether by exact case, and what for.
    Search(bool, Option<Expr>),
    /// `invoke`.
    Invoke(Call),
    /// One that no module says: its name, and which rows of its input it keeps.
    Unread(String, Keeps),
}

/// Which rows a stage that no module says gives.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Keeps {
    /// Each of its input, with more columns.
    Each,
    /// Some of them.
    Some,
    /// Any.
    Any,
}

/// An item of a list of columns.
#[verus_verify]
pub(super) struct Item {
    /// Where the query writes it.
    pub(super) at: ByteSpan,
    /// What it gives.
    pub(super) gives: Gives,
}

/// What an item gives.
#[verus_verify]
pub(super) enum Gives {
    /// `a = 1`.
    Named(String, Option<Expr>),
    /// `a + 1`, whose column Kusto names.
    Unnamed(Expr),
    /// `(a, b) = f(c)`.
    Several(Vec<String>, Option<Expr>),
}

/// A column that a stage names.
#[verus_verify]
pub(super) enum Column {
    /// By its name.
    Named(String),
    /// By a pattern, whose `*` is any text.
    Like(String),
}

/// What rows are sorted by.
#[verus_verify]
pub(super) struct Sort {
    /// The value.
    pub(super) by: Option<Expr>,
    /// Whether from the least.
    pub(super) up: bool,
    /// Whether what has no value comes first, where the query says.
    pub(super) nulls_first: Option<bool>,
}

/// `join` and `lookup`.
#[verus_verify]
pub(super) struct Join {
    /// Whether it is `lookup`.
    pub(super) looks_up: bool,
    /// Its `kind`.
    pub(super) kind: Option<String>,
    /// The table on its right.
    pub(super) right: Option<Source>,
    /// What pairs the rows; none for `where`, a condition.
    pub(super) on: Option<Vec<Expr>>,
}

/// The lists of `mv-expand` and `mv-apply`.
#[verus_verify]
pub(super) struct Expand {
    /// `kind=array`, by which a bag's entries become lists.
    pub(super) as_arrays: bool,
    /// The column that has each element's number.
    pub(super) index: Option<String>,
    /// Each list, with the type its elements are given.
    pub(super) lists: Vec<(Item, Option<Type>)>,
    /// The most elements of a list.
    pub(super) limit: Option<Expr>,
}

/// `parse` and `parse-where`.
#[verus_verify]
pub(super) struct Parse {
    /// Whether it is `parse-where`.
    pub(super) only: bool,
    /// What it reads.
    pub(super) of: Option<Expr>,
    /// `kind=regex`.
    pub(super) regex: bool,
    /// `kind=relaxed`.
    pub(super) relaxed: bool,
    /// The flags of a regular expression.
    pub(super) flags: String,
    /// The pattern, piece by piece.
    pub(super) parts: Vec<Piece>,
}

/// A piece of a pattern of `parse`.
#[verus_verify]
pub(super) enum Piece {
    /// `*`.
    Skip,
    /// A text.
    Text(String),
    /// A column; without a type it is a text.
    Column(String, Type),
    /// None of these.
    Unread,
}
