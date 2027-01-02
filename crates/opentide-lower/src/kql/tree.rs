//! A query as plain data, each name with what it stands for: what the lowering
//! and the proof of it read, in place of the parser's tree (`read` makes it).
//!
//! It holds no answer about KQL: what is here is what the text says, with the
//! parentheses gone, the chains of one connective in one list, and each name with
//! the definition that `read` found for it. A name may still be a column: only the
//! rows it is read in say so, and a column comes first. So each that may be one is written as a
//! module has a column of it: one that begins with `$` has a second one before it. The name of
//! a function, a member, a table of the workspace or an `as` is as the query writes it.
use std::collections::BTreeSet;
use std::rc::Rc;

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::types::Type;
use crate::form::Constant;

/// A query: its definitions, and the last of its tables, whose rows it gives.
#[verus_verify]
pub(super) struct Query {
    /// What it gives. It is dropped before `lets`, which has to be the last to
    /// hold them.
    pub(super) body: Tabular,
    /// Its own `let`s, in order: those that no function holds.
    pub(super) own: Vec<Rc<Let>>,
    /// The names that `declare query_parameters` declares.
    pub(super) parameters: Vec<String>,
    /// Every name the query writes, and `take`, `limit` and `scan` where it
    /// has those words.
    pub(super) names: BTreeSet<String>,
    /// Those that an `mv-expand` or an `mv-apply` makes and that nothing reads before: they say
    /// of no table that it has such a column.
    pub(super) made: BTreeSet<String>,
    /// The queries before the last.
    pub(super) before: Vec<ByteSpan>,
    /// Every `let` and query parameter, those in functions too, each after the
    /// ones it reads. It is held so that no chain of `let`s is dropped by
    /// recursion.
    pub(super) lets: Lets,
}

/// The `let`s of a query. They go one by one, the last first: a chain of ten
/// thousand, each held by the next, would run out of stack.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
    /// The `let`s of its body, in order.
    pub(super) lets: Vec<Rc<Let>>,
    /// What it gives.
    pub(super) body: Body,
    /// Whether it is a `view`.
    pub(super) is_view: bool,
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
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub(super) enum Stands {
    /// Nothing the query defines: a table, a function or a column of the
    /// workspace.
    Nothing,
    /// A `let`.
    Let(Rc<Let>),
    /// A parameter of a function, or the rows that an `as` names, by its number.
    Given(usize),
}

impl Stands {
    /// The function it stands for, with its `let`.
    pub(super) fn function(&self) -> Option<(&Let, &Function)> {
        match self {
            Self::Let(one) => match &one.of {
                Of::Function(function) => Some((one, function)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The names that the query gives, as far as one place sees them, the nearest
/// first.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Default)]
pub(super) struct Reach(pub(super) Option<Rc<Reached>>);

/// A name in reach.
#[verus_verify]
pub(super) struct Reached {
    /// The name.
    pub(super) name: String,
    /// What it stands for.
    pub(super) stands: Stands,
    /// The names before it.
    pub(super) before: Reach,
}

impl Reach {
    /// Puts a name before the others.
    pub(super) fn give(&mut self, name: &str, stands: Stands) {
        let before = std::mem::take(self);
        self.0 = Some(Rc::new(Reached {
            name: name.to_owned(),
            stands,
            before,
        }));
    }

    /// What a name stands for here: what the nearest name of that text stands for.
    #[verus_spec(r =>
        ensures
            found(*self, name@, *r),
    )]
    pub(super) fn find(&self, name: &str) -> &Stands {
        proof! { lemma_found_by_no_one(self, name@); }
        self.find_but(name, no_one)
    }

    /// The same, passing over some of what it could be: a name that `over` is
    /// true of is not the one.
    #[verus_spec(r =>
        requires
            forall|stands: &Stands| #[trigger] over.requires((stands,)),
        ensures
            found_but(*self, name@, over, *r),
    )]
    pub(super) fn find_but(&self, name: &str, over: impl Fn(&Stands) -> bool) -> &Stands {
        let mut at = self;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                forall|stands: &Stands| #[trigger] over.requires((stands,)),
                forall|r: Stands| found_but(*at, name@, over, r) ==> found_but(*self, name@, over, r),
            ensures
                at.0 is None,
            decreases *at,
        ))]
        loop {
            match &at.0 {
                None => {
                    break;
                }
                Some(one) => {
                    let same = one.name.as_str() == name;
                    if same {
                        let passed = over(&one.stands);
                        if !passed {
                            proof! {
                                reveal_with_fuel(found_but, 2);
                                assert(found_but(*at, name@, over, one.stands));
                            }
                            return &one.stands;
                        }
                    }
                    proof! {
                        reveal_with_fuel(found_but, 2);
                        assert(!same || over.ensures((&one.stands,), true));
                        assert forall|r: Stands| found_but(one.before, name@, over, r)
                            implies #[trigger] found_but(*self, name@, over, r) by {
                            assert(found_but(*at, name@, over, r));
                        }
                    }
                    at = &one.before;
                }
            }
        }
        proof! {
            reveal_with_fuel(found_but, 2);
            assert(found_but(*at, name@, over, Stands::Nothing));
        }
        &Stands::Nothing
    }
}

/// A name passed over for none.
#[verus_spec(r =>
    ensures
        r == false,
)]
fn no_one(_: &Stands) -> bool {
    false
}

impl Drop for Reach {
    /// One name after another: ten thousand would else run out of stack.
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(one) = next {
            next = Rc::into_inner(one).and_then(|mut one| one.before.0.take());
        }
    }
}

/// A name.
#[verus_verify]
pub(super) struct Name {
    /// The name, without brackets and quotes.
    pub(super) text: String,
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

impl Expr {
    /// The call it is, `not(…)` among them.
    pub(super) fn call(&self) -> Option<&Call> {
        match &self.says {
            Says::Call(call) | Says::Not(call) => Some(call),
            _ => None,
        }
    }

    /// Whether parentheses stand around it.
    pub(super) fn is_in_parentheses(&self) -> bool {
        self.at != self.outer
    }

    /// The literal it is, with no parentheses around it.
    pub(super) fn literal(&self) -> Option<&Literal> {
        match &self.says {
            Says::Literal(literal) if !self.is_in_parentheses() => Some(literal),
            _ => None,
        }
    }
}

/// What an expression says.
#[verus_verify]
pub(super) enum Says {
    /// `a and b and c`, whatever the parentheses between them.
    All(Vec<Expr>),
    /// `a or b or c`, the same.
    Any(Vec<Expr>),
    /// `not(a)`: the call, whose one argument is what it negates.
    Not(Call),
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
    /// A literal.
    Literal(Literal),
    /// `dynamic(…)`, by its value.
    Dynamic(Constant),
    /// `*`.
    Star,
    /// One that no module says, by what a box of it is called.
    Unread(String),
}

/// A literal that is no `dynamic(…)`.
#[verus_verify]
pub(super) struct Literal {
    /// Its value and type; none for one whose form nobody could read.
    pub(super) value: Option<(Constant, Type)>,
    /// The text that a column it names would have: `d["a"]` names `d_a`. Of `real(5)` it is `5`,
    /// and of a `decimal` there is none.
    pub(super) key: String,
    /// Its strings, run together; empty for one that is no string.
    pub(super) strings: String,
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

#[verus_verify]
impl Sign {
    /// As the query writes it.
    pub(super) const fn text(self) -> &'static str {
        match self {
            Self::Plus => "+",
            Self::Minus => "-",
            Self::Times => "*",
            Self::Over => "/",
            Self::Modulo => "%",
        }
    }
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
    /// For `table(…)`, whose name of a table is a value: the names in reach.
    pub(super) reach: Reach,
}

impl Call {
    /// That of a function by its name alone.
    pub(super) fn bare(name: &str, at: ByteSpan, stands: &Stands) -> Self {
        Self {
            at,
            name: name.to_owned(),
            stands: stands.clone(),
            args: Vec::new(),
            reach: Reach::default(),
        }
    }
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

impl Argument {
    /// Where the query writes it.
    pub(super) fn at(&self) -> ByteSpan {
        match self {
            Self::Of(of) => of.outer,
            Self::Named(.., at) | Self::Star(at) | Self::Other(at) => *at,
        }
    }

    /// Whether it is `*`, with no parentheses around it.
    pub(super) fn is_star(&self) -> bool {
        match self {
            Self::Star(_) => true,
            Self::Of(of) => matches!(of.says, Says::Star) && !of.is_in_parentheses(),
            Self::Named(..) | Self::Other(_) => false,
        }
    }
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
    /// What a `search` after its last stage calls its rows.
    pub(super) called: Called,
}

/// What a `search` stage calls the rows before it in its column `$table`, as
/// measured.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub(super) enum Called {
    /// A table of the workspace, by its name.
    Table(String),
    /// `Q` of an `as Q`, and "`search_arg0`" of rows that are no table.
    Named(String),
    /// Tables of the workspace one after the other: each row by its event's.
    OfEvent,
    /// What nothing here says.
    Unsaid,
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
    /// A call that may give a table: a [`Says::Call`] or a [`Says::Not`].
    Call(Box<Expr>),
    /// `workspace("w").f(…)`: the same in another place, which is never read as
    /// a value.
    Qualified(Box<Expr>),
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
    /// `project-reorder`: the columns that come first, and the order that is written after each.
    Reorder(Vec<Column>, Vec<Option<Ranks>>),
    /// `project-rename`: each new name with the old.
    Rename(Vec<(String, String)>),
    /// `count`, with the name of its column.
    Count(String),
    /// `distinct`: whether it has a `*`, and the rest.
    Distinct(bool, Vec<Item>),
    /// `take`, `limit` and `sample`, by the word it is written with.
    Take(String, Option<Expr>),
    /// `top`, which has one key, and a `sort` with the `take` right after it, which may have more.
    Top(Option<Expr>, Vec<Sort>),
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
    /// `search`: whether by exact case, what for, and what it calls the rows
    /// before it.
    Search(bool, Option<Expr>, Called),
    /// `invoke`.
    Invoke(Call),
    /// A stage of our own at the end of a table whose reader is outside it: the
    /// columns whose lists that reader makes rows of. It changes no row.
    Listed(Vec<String>),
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

impl Item {
    /// The call that it is, by itself or under names, and those.
    pub(super) fn call(&self) -> Option<(&Call, Vec<&str>)> {
        let (of, names) = match &self.gives {
            Gives::Unnamed(of) => (of, Vec::new()),
            Gives::Named(name, of) => (of.as_ref()?, vec![name.as_str()]),
            Gives::Several(names, of) => (of.as_ref()?, names.iter().map(String::as_str).collect()),
        };
        Some((of.call()?, names))
    }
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

/// The order that `project-reorder` has the columns of a pattern in.
#[derive(Clone, Copy)]
#[verus_verify]
pub(super) struct Ranks {
    /// `desc`, and not `asc`.
    pub(super) down: bool,
    /// `granny-asc` and `granny-desc`: a run of digits is a number.
    pub(super) numbers: bool,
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
    /// Whether a list may be a column that is a copy of another, whose own list is then read.
    pub(super) copied: bool,
    /// The columns whose lists the stages after this one make rows of, by each name they
    /// have on the way there: an element of such a name keeps its list.
    pub(super) later: Vec<String>,
    /// The columns that the query shows the rows to have, by reading them before the stage or in
    /// its lists ([`super::shown`]).
    pub(super) shown: BTreeSet<String>,
    /// Of an `mv-apply`, every name that its lists and its pipeline write. None where one of
    /// them may read another table: a plan with a name is read outside of the row.
    pub(super) asked: Option<Vec<Name>>,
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
    /// A column: the type the pattern reads it as, a text where none is written,
    /// and the one it is declared with, which differ for a table's alone.
    Column(String, Type, Type),
    /// None of these.
    Unread,
}

verus! {

/// What the nearest name of a text stands for, in the names in reach: nothing
/// where there is none.
pub(super) open spec fn found(at: Reach, name: Seq<char>, r: Stands) -> bool
    decreases at,
{
    match at.0 {
        Some(one) => if one.name@ == name {
            r == one.stands
        } else {
            found(one.before, name, r)
        },
        None => r == Stands::Nothing,
    }
}

/// The same where `over` is true of a name that is passed over: the nearest
/// that has the text and that `over` is false of.
#[verifier::prophetic]
pub(super) open spec fn found_but<F: Fn(&Stands) -> bool>(
    at: Reach,
    name: Seq<char>,
    over: F,
    r: Stands,
) -> bool
    decreases at,
{
    match at.0 {
        Some(one) => (one.name@ == name && over.ensures((&one.stands,), false) && r == one.stands)
            || ((one.name@ != name || over.ensures((&one.stands,), true)) && found_but(
            one.before,
            name,
            over,
            r,
        )),
        None => r == Stands::Nothing,
    }
}

/// Passing over none is not passing over.
proof fn lemma_found_by_no_one(at: &Reach, name: Seq<char>)
    ensures
        forall|r: Stands| found_but(*at, name, no_one, r) ==> #[trigger] found(*at, name, r),
    decreases *at,
{
    match &at.0 {
        Some(one) => {
            lemma_found_by_no_one(&one.before, name);
            assert(forall|b: bool| no_one.ensures((&one.stands,), b) ==> b == false);
            assert forall|r: Stands| found_but(*at, name, no_one, r) implies #[trigger] found(
                *at,
                name,
                r,
            ) by {
                if one.name@ == name {
                    assert(r == one.stands);
                } else {
                    assert(found_but(one.before, name, no_one, r));
                    assert(found(one.before, name, r));
                }
            }
        },
        None => {},
    }
}

} // verus!
