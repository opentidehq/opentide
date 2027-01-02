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
    /// Its word, and its sign where that is no `=`: `earliest`, `earliest!=`.
    pub(super) word: String,
    /// Its value, without double quotes.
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
    /// `[ … ]`: its pipeline, where it has one, and the whole as it is written.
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
    /// The whole term, as it is written.
    pub(super) text: String,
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
    /// What is between its parentheses, as it is written but for the white space
    /// and the comments around it; none where a macro, a search or a comment
    /// stands inside it.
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
    /// Where it is, without the parentheses around it. A chain of `AND` or `OR`
    /// is from its first part to its last, each without its parentheses.
    pub(super) at: At,
    /// The same with them.
    pub(super) outer: At,
    /// The bytes it takes, parentheses and all, in the text that was read,
    /// which has the macros expanded; for the side of an `XOR` that has parts
    /// of its own, from the first part to the last. What is written there names a box of an
    /// expression, and the list that `mvmap` goes through.
    pub(super) read: (usize, usize),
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
    /// `a IN `m``: a macro nobody gave stands for the list.
    AmongMacro(Box<Expr>, Called),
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
    /// Where it starts once the macros are expanded, which no two stages of a search share. What
    /// is open of one stage goes by it.
    pub(super) starts: u64,
    /// Its command, in small letters. A search without the word has its first
    /// term here, and a macro its call.
    pub(super) name: String,
    /// What a box of it is given: an option's name with its value, or a text.
    /// Nothing for a search or a macro, which are never boxed this way, and the
    /// whole stage as one text where it has more than a hundred.
    pub(super) given: Vec<(Option<String>, String)>,
    /// Its options, wherever they stand in it.
    pub(super) options: Vec<Opt>,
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
    /// `where`: its condition, where it has one.
    Where(Option<Expr>),
    /// `eval`: what it sets; none where a part of it is no `name=value`.
    Eval(Option<Vec<Assigned>>),
    /// `stats`, `chart`, `eventstats` and `streamstats`.
    Counts(Counts),
    /// `top` and `rare`: the words after the command.
    Top(Vec<Word>),
    /// `tstats`.
    Tstats(Tstats),
    /// `bin`, `bucket` and `discretize`: the words after the command.
    Bin(Vec<Word>),
    /// `table` and `fields`.
    Columns(Columns),
    /// `rename`: the old and the new name of each item; none where an item is
    /// no `a as b`.
    Rename(Option<Vec<(String, String)>>),
    /// `regex`: its one part; none where it has not one, or one of another
    /// shape.
    Regex(Option<Tested>),
    /// `rex` and `erex`: what the one pattern holds between its quotes, or all
    /// of one without quotes, as it is written; none where there is not one.
    Rex(Option<String>),
    /// `fillnull`: the fields it names; none where one is no name.
    Fill(Option<Vec<String>>),
    /// `head` and `tail`.
    Head(Cut),
    /// `sort`.
    Sort(Sort),
    /// `dedup`.
    Dedup(Dedup),
    /// `makemv`.
    Makemv(Makemv),
    /// `nomv`: its field, where it has one.
    Nomv(Option<String>),
    /// `mvexpand`: its field, where it has one.
    Mvexpand(Option<String>),
    /// `append`: the pipeline of its subsearch, where it has one.
    Append(Option<Pipeline>),
    /// `join`: the pipeline of its subsearch, where it has one; the fields it
    /// names, no field where a macro stands among them; and every name of this
    /// stage and of those after it, the values aside (`read::names_from`).
    Join(Option<Pipeline>, Vec<String>, Vec<String>),
    /// `multisearch`: the pipeline of each subsearch, where it has one; none
    /// where a part is no subsearch.
    Multisearch(Option<Vec<Option<Pipeline>>>),
    /// `lookup`; none where a macro or a subsearch stands in it, or a field has
    /// no name.
    Lookup(Option<Lookup>),
    /// `inputlookup` that begins its pipeline; none where it names no table.
    Inputlookup(Option<Inputlookup>),
    /// `makeresults`: whether anything stands after it but options.
    Makeresults(bool),
    /// `strcat`: the words after the command.
    Strcat(Vec<Word>),
    /// `convert`: the words after the command.
    Convert(Vec<Word>),
    /// A command that writes the rows somewhere.
    Writes(Writes),
    /// `spath`: the first name or text it has, where it has one.
    Spath(Option<String>),
    /// One of which nothing but its name is read: the lowering takes `reverse`,
    /// and no other of them.
    Unread,
}

/// A word after a command, which is no option.
#[verus_verify]
pub(super) struct Word {
    /// What it is.
    pub(super) kind: WordKind,
    /// It as it is written.
    pub(super) text: String,
    /// The name it is written as: without its double quotes.
    pub(super) name: String,
}

/// What a word after a command is.
#[verus_verify]
pub(super) enum WordKind {
    /// A number.
    Number,
    /// A name without quotes.
    Name,
    /// A text in quotes.
    Quoted,
    /// `f(a)`: where the parentheses hold one part, the function in small
    /// letters and the name of that part. `None` too where that is a macro.
    Call(Option<(String, String)>),
    /// Anything else.
    Other,
}

/// One part of an `eval`, `name=value`.
#[verus_verify]
pub(super) struct Assigned {
    /// Where it is.
    pub(super) at: At,
    /// Whether a `-` stands before the name.
    pub(super) minus: bool,
    /// The name it sets; empty where there is none.
    pub(super) name: String,
    /// The value, where it has a name and a value.
    pub(super) value: Option<Expr>,
}

/// What `stats`, `chart`, `eventstats` and `streamstats` say.
#[verus_verify]
pub(super) struct Counts {
    /// What is computed, in order.
    pub(super) items: Vec<Item>,
    /// The names after `by`, as often as they are written; none where one is
    /// no name.
    pub(super) by: Option<Vec<String>>,
    /// What stands after `over`: each a name, where it is one without quotes.
    pub(super) over: Vec<Option<String>>,
    /// Whether it has a `where`.
    pub(super) has_where: bool,
}

/// One item of a list of aggregates.
#[verus_verify]
pub(super) struct Item {
    /// Where it is.
    pub(super) at: At,
    /// The function as it is written and what it reads, a field without its
    /// double quotes, of the item's first part; none for an item without a part, such as a macro.
    pub(super) same: Option<(String, String)>,
    /// What it asks for; none where it has not the shape of an aggregate.
    pub(super) asks: Option<Aggregation>,
}

/// `f(x) as name`.
#[verus_verify]
pub(super) struct Aggregation {
    /// The function, as it is written.
    pub(super) function: String,
    /// The name after `as`, where it has one.
    pub(super) alias: Option<String>,
    /// What it reads, where it has parentheses: [`Reads::Other`] where nothing is in them,
    /// which is every field to Splunk.
    pub(super) of: Option<Reads>,
}

/// What an aggregate reads.
#[verus_verify]
pub(super) enum Reads {
    /// A field, and where its name is.
    Name(At, String),
    /// A call, such as `eval(x>1)`.
    Call {
        /// The whole call, as it is written.
        text: String,
        /// Its function, in small letters.
        word: String,
        /// What is between its parentheses, where that is one part.
        inner: Option<Expr>,
    },
    /// Anything else.
    Other,
}

/// What `tstats` says.
#[verus_verify]
pub(super) struct Tstats {
    /// What is computed, in order.
    pub(super) items: Vec<Item>,
    /// The names after `by`, as often as they are written; none where one is
    /// no name.
    pub(super) by: Option<Vec<String>>,
    /// Whether a macro stands among its parts.
    pub(super) has_macro: bool,
    /// What it reads from.
    pub(super) source: Source,
    /// The terms after `where`, where it has them.
    pub(super) terms: Option<Search>,
}

/// What `tstats` reads from.
#[verus_verify]
pub(super) enum Source {
    /// No `from`: the events.
    Events,
    /// `from datamodel=` with the name of a model.
    Model(String),
    /// Another `from`.
    Other,
}

/// What `table` and `fields` say.
#[verus_verify]
pub(super) struct Columns {
    /// Whether a `-` stands after the command.
    pub(super) minus: bool,
    /// The names it lists; none where one is no name.
    pub(super) names: Option<Vec<String>>,
}

/// What `regex` tests.
#[verus_verify]
pub(super) enum Tested {
    /// A text, as it is written.
    Text(String),
    /// `name=value` or `name!=value`, as it is written.
    Compared(String),
}

/// What `head` and `tail` say.
#[verus_verify]
pub(super) struct Cut {
    /// Whether a part is no number and no option.
    pub(super) other: bool,
    /// Whether it has a part at all.
    pub(super) parts: bool,
    /// The number that stands by itself, as it is written.
    pub(super) number: Option<String>,
}

/// What `sort` says.
#[verus_verify]
pub(super) struct Sort {
    /// The number that stands by itself, as it is written.
    pub(super) number: Option<String>,
    /// Whether it ends in `desc`.
    pub(super) turned: bool,
    /// The fields it sorts by; none for one of another shape.
    pub(super) keys: Vec<Option<SortKey>>,
}

/// A field that `sort` and `dedup … sortby` sort by.
#[verus_verify]
pub(super) struct SortKey {
    /// The sign before it, where it has one: whether it is `-`.
    pub(super) sign: Option<bool>,
    /// Whether white space or a comment stands between the sign and the rest.
    pub(super) apart: bool,
    /// The function around the name, in small letters, where it has one.
    pub(super) how: Option<String>,
    /// The field's name.
    pub(super) name: String,
}

/// What `dedup` says.
#[verus_verify]
pub(super) struct Dedup {
    /// Whether a part is no field, sort key, number or option.
    pub(super) other: bool,
    /// The fields it names.
    pub(super) names: Vec<String>,
    /// The fields after `sortby`; none for one of another shape.
    pub(super) keys: Vec<Option<SortKey>>,
    /// The number that stands by itself, as it is written.
    pub(super) number: Option<String>,
}

/// What `makemv` says.
#[verus_verify]
pub(super) struct Makemv {
    /// The text after `delim=`, where there is one.
    pub(super) by: Option<String>,
    /// Its last name, where it has one; none where its delimiter is not read.
    pub(super) field: Option<String>,
    /// Whether the field may hold a list that an earlier command of the same
    /// pipeline put together with something else than a line feed.
    pub(super) joined: bool,
}

/// What `lookup` says.
#[verus_verify]
pub(super) struct Lookup {
    /// The table, where it names one.
    pub(super) name: Option<String>,
    /// The fields before `output`: each column with the field it is beside.
    pub(super) keys: Vec<(String, String)>,
    /// The fields after it, the same way.
    pub(super) outputs: Vec<(String, String)>,
    /// Whether it says `outputnew`.
    pub(super) only_new: bool,
}

/// What `inputlookup` says.
#[verus_verify]
pub(super) struct Inputlookup {
    /// The table.
    pub(super) name: String,
    /// Every name and text of this stage and of the 200 after it, the table's
    /// own aside.
    pub(super) columns: Vec<String>,
    /// The terms after `where`, where it has them.
    pub(super) terms: Option<Search>,
}

/// What a command that writes says.
#[verus_verify]
pub(super) struct Writes {
    /// Whether a connective stands anywhere in it.
    pub(super) joins: bool,
    /// Its first name or text.
    pub(super) table: Option<String>,
    /// Its first word that is no option, as a name.
    pub(super) argument: Option<String>,
}
