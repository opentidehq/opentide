//! What a query says, as plain data, for the lowering to the detection MIR
//! (`opentide-lower`): no parentheses, one list for a chain of one connective, and each
//! name, text and pattern read once. [`read`] makes it of the parser's tree.
//!
//! It says how a query is written, and of the catalogue only which function a call names.
//! The type of a part, the value of a constant and the column that a name stands for are
//! not in it: whoever reads the data finds them.
//!
//! Verus: out of scope (rule 4): [`read`] walks `rowan` trees. The types are plain data

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::check::gates::SyntaxElement;
use crate::constants::{Constant, Constants, Is};
use crate::sides::{Against, Kind as Role, Sides, Told, can_be_list};
use crate::syntax::SyntaxKind as K;
use crate::{Catalog, SyntaxNode, parser};
use rowan::NodeOrToken;

/// How deep expressions and pipelines may be in each other. What is deeper is
/// [`Says::Deep`] or [`Does::Deep`], so that a reader of the parts may call itself for
/// each one on a small stack. An expression counts as one level, but for those whose
/// reading takes more stack: a call, a cast, `LIKE`, `:`, a subquery and a branch, and a
/// chain of signs, which counts one for each sign.
pub const DEEPEST: usize = 256;

/// What the arguments of a call and the value of a cast are deeper by.
const CALL: usize = 6;

/// What the operands of `LIKE` and `:` are deeper by.
const MATCH: usize = 3;

/// What the query of an `IN` is deeper by.
const IN_QUERY: usize = 6;

/// What a branch and a subquery of `FROM` are deeper by.
const BRANCH: usize = 2;

/// A query that does not parse.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread {
    /// Where the parser stopped.
    pub at: ByteSpan,
    /// What it says of it.
    pub says: String,
}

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
    /// Each name and name pattern that it writes, at any depth, in the order of the text,
    /// as [`Pattern::name`] has it. One with a parameter or a comment in it is left out.
    pub names: Vec<String>,
    /// Each `AND`, `OR` and `NOT` that the tree does not have as the query writes it, since
    /// Elasticsearch writes another one before it reads a row.
    pub simplified: Vec<ByteSpan>,
    /// Each part of those that is not in the tree as the query writes it: it is there in
    /// another place, or Elasticsearch drops it.
    pub dropped: Vec<ByteSpan>,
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
    /// Which of [`Query::names`] it writes: the number of the first, and of the first
    /// after them.
    pub names: (usize, usize),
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
    /// `RENAME a AS b, c = d`.
    Rename(Vec<Rename>),
    /// `SORT a DESC NULLS LAST`.
    Sort(Vec<Key>),
    /// `LIMIT 10 BY a`: how many, and of what each.
    Limit(Expr, Vec<Expr>),
    /// `STATS n = COUNT(*) WHERE a BY b`, and `INLINE STATS`.
    Stats(Stats),
    /// `MV_EXPAND a`: the column.
    Expand(Expr),
    /// `GROK a "…"`, with one pattern that is a text.
    Grok(Grok),
    /// `FORK (…) (…)`.
    Fork(Vec<Pipeline>),
    /// `LOOKUP JOIN t ON a, b`, and the other joins.
    Join(Join),
    /// `DEDUP`.
    Dedup,
    /// Any other command, and a `GROK` that has two patterns or no text for one.
    Other(Other),
    /// A branch or a subquery that is in more than [`DEEPEST`] others: all of it.
    Deep,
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
    /// The column it makes.
    pub name: Title,
    /// Its value.
    pub value: Expr,
    /// The condition after `WHERE`, for an aggregate.
    pub only: Option<Expr>,
    /// Whether Elasticsearch takes that condition for a `WHERE` of the query: where every
    /// aggregate of a `STATS` without `BY` has the same one
    /// (`ExtractAggregateCommonFilter.java`). Of a field that a later one replaces it says
    /// nothing.
    pub is_filter: bool,
}

/// What names the column of a field.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Title {
    /// The name before the `=`, or the column that the whole field is.
    Name(String),
    /// The text of the whole field.
    Text,
    /// None: the name before the `=` has a parameter or a comment in it.
    Parameter,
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
    /// Where the query writes it.
    pub at: ByteSpan,
    /// The whole name, its backquotes read, with its stars; none for one with a
    /// parameter or a comment in it.
    pub name: Option<String>,
    /// The texts between its stars: one for a name without any. A `*` in backquotes is a
    /// character.
    pub pieces: Vec<String>,
}

/// A clause of `RENAME`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rename {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// The old name and the new one; none where one of them has a parameter or a
    /// comment in it.
    pub names: Option<(String, String)>,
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

/// `GROK` with one pattern.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grok {
    /// What it reads.
    pub of: Expr,
    /// Whether a box of the command takes that as a value: a name, a call, a text or
    /// what parentheses hold. Else it takes its text.
    pub is_value: bool,
    /// The pattern: a [`Says::Text`] with a text.
    pub pattern: Expr,
    /// The columns that the pattern sets, where its text says which.
    pub sets: Option<Vec<String>>,
}

/// `LOOKUP JOIN t ON a`, `LEFT JOIN t ON a == b`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Join {
    /// Its name in the catalogue, in lower case.
    pub name: String,
    /// Each part of it, in order.
    pub parts: Vec<Given>,
    /// The index and the columns, of a `LOOKUP JOIN` on columns alone, none with a
    /// parameter.
    pub lookup: Option<Lookup>,
}

/// What a `LOOKUP JOIN` on columns joins.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lookup {
    /// Where the query writes the index, inside of the quotes it may have.
    pub index: ByteSpan,
    /// The columns after `ON`.
    pub on: Vec<String>,
}

/// A command that is read only as far as a box of it needs.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Other {
    /// Its name in the catalogue, in lower case.
    pub name: String,
    /// Which command it is.
    pub kind: Command,
    /// Each part of it, in order, but for its options.
    pub parts: Vec<Given>,
    /// The name that stands first in it, where one does: what an answer goes under.
    pub target: Option<String>,
    /// Whether a `=` stands in it.
    pub is_assigned: bool,
    /// Whether it says `AS`.
    pub has_as: bool,
    /// Whether it has options after `WITH`.
    pub has_options: bool,
    /// The columns that the text of a `DISSECT` pattern or the `WITH` of `ENRICH`
    /// names.
    pub sets: Option<Vec<String>>,
}

/// Which command an [`Other`] is, as far as one is told from another.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    /// `CHANGE_POINT`.
    ChangePoint,
    /// `COMPLETION`.
    Completion,
    /// `DISSECT`.
    Dissect,
    /// `ENRICH`.
    Enrich,
    /// `GROK`.
    Grok,
    /// `IP_LOCATION`.
    IpLocation,
    /// `REGISTERED_DOMAIN`.
    RegisteredDomain,
    /// `SAMPLE`.
    Sample,
    /// `URI_PARTS`.
    UriParts,
    /// `USER_AGENT`.
    UserAgent,
    /// Any other.
    Else,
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
    /// Whether a parameter is anywhere in it.
    pub has_parameter: bool,
    /// Whether the name of a column is anywhere in it.
    pub has_name: bool,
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
    /// A column, its backquotes read; none for a name with a parameter or a comment in it.
    Name(Option<String>),
    /// `-a`.
    Minus(Box<Expr>),
    /// `a + b - c`, `a * b / c`: the first, and each other with the sign before it.
    Chain(Box<Expr>, Vec<(Sign, Expr)>),
    /// `a::integer`: the type, without its backquotes and in lower case.
    Cast(Box<Expr>, String),
    /// `f(a, b)`.
    Call(Call),
    /// `a AND b`: one list for a chain of them, whatever its parentheses. Only beside a side
    /// that can be a list of booleans is one in parentheses on the right a part of its own.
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
    /// The `*` that a call is given.
    Star,
    /// `{"a": 1}`, which a call is given.
    Options,
    /// An expression that is not read: one that is in more than [`DEEPEST`] others and
    /// pipelines, and a condition of which no rule says what Elasticsearch makes.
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
    /// Whether the query writes the name in backquotes.
    pub is_quoted: bool,
    /// What it is given, in order: a value, a [`Says::Star`] or [`Says::Options`].
    pub args: Vec<Expr>,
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

// ---- Reading the tree

/// What `source` says; `None` where it is no query.
///
/// # Errors
///
/// When it does not parse.
// unproved(library): it walks the parser's `rowan` tree, which Verus cannot read
pub fn read(source: &str) -> Result<Option<Query>, Unread> {
    let parsed = parser::parse(source);
    if let Some(error) = parsed.errors.first() {
        let (from, to) = (error.gap.start(), error.gap.end());
        return Err(Unread {
            at: ByteSpan::new(from.into(), to.into()),
            says: error.message.clone(),
        });
    }
    let root = SyntaxNode::new_root(parsed.green);
    let Some(query) = root.children().find(|n| n.kind() == K::QUERY) else {
        return Ok(None);
    };
    let mut reader = Reader {
        source,
        parameters: Vec::new(),
        columns: Vec::new(),
        named: Vec::new(),
        words: Vec::new(),
        starts: Vec::new(),
        is_ordered: false,
        is_where: Cell::new(false),
        is_inside: Cell::new(false),
        simplified: RefCell::new(Vec::new()),
        dropped: RefCell::new(Vec::new()),
        seen: RefCell::new(BTreeMap::new()),
        together: RefCell::new(BTreeMap::new()),
        unsaid: RefCell::new(BTreeMap::new()),
        copies: BTreeMap::new(),
    };
    for token in query.descendants_with_tokens() {
        if let NodeOrToken::Token(token) = token
            && !matches!(token.kind(), K::WHITESPACE | K::COMMENT)
        {
            let of = token.text_range();
            let (start, end) = (usize::from(of.start()), usize::from(of.end()));
            let text = token.kind().keyword_text();
            let text = text.unwrap_or_else(|| crate::cut(source, start, end));
            reader.take_word(token.kind(), text, start);
        }
    }
    let mut names = Vec::new();
    let mut is_limited = false;
    for node in query.descendants() {
        let start = at(&node).start;
        match node.kind() {
            K::PARAMETER => reader.parameters.push(start),
            K::QUALIFIED_NAME => reader.columns.push(start),
            K::LIMIT_COMMAND => is_limited |= !has(&node, K::BY_KW),
            K::SORT_COMMAND | K::STATS_COMMAND | K::INLINE_STATS_COMMAND => {
                reader.is_ordered = true;
            }
            _ => {}
        }
        if matches!(node.kind(), K::QUALIFIED_NAME | K::NAME_PATTERN)
            && let Some(name) = reader.name(&node)
        {
            reader.named.push(start);
            names.push(name);
        }
    }
    reader.take_renames(&query);
    reader.copies = reader.copied(&query);
    let mut main = reader.pipeline(&query, 0);
    if !reader.is_ordered && newest_first(&mut main) {
        let end = main.steps.len();
        sort_at(&mut main, end);
    }
    let settings = root
        .children()
        .filter(|n| n.kind() == K::SET_COMMAND)
        .map(|n| at(&n))
        .collect();
    Ok(Some(Query {
        main,
        settings,
        is_limited,
        names,
        simplified: reader.simplified.into_inner(),
        dropped: reader.dropped.into_inner(),
    }))
}

/// How many rows the engine keeps of a subquery with a `SORT` and no `LIMIT`.
const SORTED_ROWS: &str = "10000";

/// The `LIMIT` that Elasticsearch puts after a subquery of a union whose `SORT` has none after
/// it (`appendLimitIfNeededForOrderBy` of `PushDownFilterAndLimitIntoUnionAll.java`). Measured
/// on 9.5.6: `FROM big, (FROM big | SORT k) | STATS n = COUNT(*)` of 12,000 rows is 22,000.
fn bound_sort(of: &mut Pipeline) {
    let sort = of
        .steps
        .iter()
        .rposition(|s| matches!(s.does, Does::Sort(_)));
    let cut = of.steps.iter().rposition(is_cut);
    if let Some(last) = of.steps.last()
        && sort > cut
    {
        let count = made(last.at, Says::Number(SORTED_ROWS.to_owned()));
        let step = added(last, Does::Limit(count, Vec::new()));
        of.steps.push(step);
    }
}

/// The `SORT @timestamp DESC` that Elasticsearch puts before the first `LIMIT` of a `TS`, or at
/// its end, where the query has no `SORT` and no `STATS` (`AddImplicitTimestampSort` of
/// `Analyzer.java`). Measured on 9.5.6: `TS m | LIMIT 3` gives the three newest, also in a
/// subquery, in the query of an `IN` and in a branch of a `FORK`. It is only written where
/// `@timestamp` is surely still the events' own; without it there is no order. Whether the
/// rows have no order yet and get one at the next `LIMIT`, or at the end of the query.
fn newest_first(of: &mut Pipeline) -> bool {
    let mut is_newest = match of.steps.first_mut().map(|step| &mut step.does) {
        Some(Does::From(source)) => {
            let waits = source.subqueries.iter_mut().map(newest_first);
            let waits: Vec<bool> = waits.collect();
            // A union has no order.
            match waits.as_slice() {
                [] => source.is_series,
                [waits] => *waits && source.indices.is_empty(),
                _ => false,
            }
        }
        _ => false,
    };
    for (n, step) in of.steps.iter_mut().enumerate().skip(1) {
        if is_cut(step) {
            if is_newest {
                sort_at(of, n);
            }
            return false;
        }
        if let Does::Fork(branches) = &mut step.does {
            if is_newest {
                branches.iter_mut().for_each(before_cut);
            }
            return false;
        }
        is_newest &= keeps_clock(&step.does);
    }
    is_newest
}

/// Puts the order of a `TS` before the first `LIMIT` of a branch, if it has one.
fn before_cut(of: &mut Pipeline) {
    let cut = of.steps.iter().position(is_cut);
    let before = of.steps.get(..cut.unwrap_or(0)).unwrap_or_default();
    if let Some(cut) = cut
        && before.iter().all(|step| keeps_clock(&step.does))
    {
        sort_at(of, cut);
    }
}

/// Puts `SORT @timestamp DESC` before the step at a place, or at the end.
fn sort_at(of: &mut Pipeline, place: usize) {
    if let Some(step) = of.steps.get(place.saturating_sub(1)) {
        let mut by = made(step.at, Says::Name(Some(CLOCK.to_owned())));
        by.has_name = true;
        let key = Key {
            by,
            is_descending: true,
            nulls_first: Some(false),
        };
        let step = added(step, Does::Sort(vec![key]));
        of.steps.insert(place, step);
    }
}

/// The column of the events' time.
const CLOCK: &str = "@timestamp";

/// Whether a step is a `LIMIT` of all rows.
fn is_cut(step: &Step) -> bool {
    matches!(&step.does, Does::Limit(_, by) if by.is_empty())
}

/// A step that the query does not write, after one that it does.
fn added(after: &Step, does: Does) -> Step {
    Step {
        at: after.at,
        does,
        names: (after.names.1, after.names.1),
    }
}

/// An expression that the query does not write.
fn made(at: ByteSpan, says: Says) -> Expr {
    Expr {
        at,
        outer: at,
        has_parameter: false,
        has_name: false,
        says,
    }
}

/// Whether `@timestamp` is surely the same column after a command.
fn keeps_clock(does: &Does) -> bool {
    match does {
        Does::Where(_) | Does::Limit(..) => true,
        Does::Eval(fields) => fields.iter().all(|field| match &field.name {
            Title::Name(name) => name != CLOCK,
            Title::Text => true,
            Title::Parameter => false,
        }),
        Does::Keep(patterns) => patterns.iter().any(|p| p.name.is_some() && is_of(p, CLOCK)),
        Does::Drop(patterns) => patterns
            .iter()
            .all(|p| p.name.is_some() && !is_of(p, CLOCK)),
        Does::Rename(clauses) => clauses.iter().all(|clause| {
            let names = clause.names.as_ref();
            names.is_some_and(|(old, new)| old != CLOCK && new != CLOCK)
        }),
        Does::Expand(of) => matches!(&of.says, Says::Name(Some(name)) if name != CLOCK),
        Does::Grok(grok) => lacks_clock(grok.sets.as_ref()),
        Does::Other(of) => of.kind == Command::Sample || lacks_clock(of.sets.as_ref()),
        _ => false,
    }
}

/// Whether a name is one of a pattern's.
// unproved(library): `str`'s searches
fn is_of(pattern: &Pattern, name: &str) -> bool {
    let Some((first, rest)) = pattern.pieces.split_first() else {
        return false;
    };
    let Some((last, middle)) = rest.split_last() else {
        return first == name;
    };
    let Some(mut left) = name.strip_prefix(first.as_str()) else {
        return false;
    };
    for piece in middle {
        let Some((_, after)) = left.split_once(piece.as_str()) else {
            return false;
        };
        left = after;
    }
    left.ends_with(last.as_str())
}

/// Whether the columns that a command sets are known and the time is none of them.
fn lacks_clock(sets: Option<&Vec<String>>) -> bool {
    sets.is_some_and(|names| names.iter().all(|name| name != CLOCK))
}

/// The place of a name without the quotes it is written in, one or three on each side.
// unproved(library): `str::strip_prefix` and `str::strip_suffix`
fn inside_quotes(at: ByteSpan, raw: &str) -> ByteSpan {
    let is_in = |quotes: &str| {
        raw.strip_prefix(quotes)
            .is_some_and(|rest| rest.ends_with(quotes))
    };
    let three = "\"\"\"";
    let skip = if is_in(three) {
        three.len()
    } else {
        usize::from(is_in("\""))
    };
    ByteSpan::new(at.start + skip, at.end - skip)
}

/// Where a node is.
// unproved(library): it reads a `rowan` node
fn at(node: &SyntaxNode) -> ByteSpan {
    let of = node.text_range();
    ByteSpan::new(of.start().into(), of.end().into())
}

/// Whether a node has a token of a kind.
// unproved(library): it walks a `rowan` node
fn has(node: &SyntaxNode, kind: K) -> bool {
    node.children_with_tokens().any(|c| c.kind() == kind)
}

/// Whether one of the places, in their order, is within a part of the text.
// unproved(pending #5242)
fn holds(places: &[usize], at: ByteSpan) -> bool {
    let first = places.partition_point(|place| *place < at.start);
    places.get(first).is_some_and(|place| *place < at.end)
}

/// What parentheses hold. A `+` before a value is that value.
// unproved(library): it walks `rowan` nodes
fn bare(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    while node.kind() == K::PARENTHESIZED_EXPRESSION
        || node.kind() == K::UNARY_EXPRESSION && !has(&node, K::MINUS)
    {
        match node.children().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// What each `n IS NULL` tests that is a side of an `AND` in a condition, or all of it, and where
/// that `AND` is: `within` for the outermost. `NOT n IS NOT NULL` is none: it is read only after
/// the sums are solved.
// unproved(library): it walks a `rowan` node
fn asks_null(node: &SyntaxNode, within: ByteSpan) -> Vec<(ByteSpan, ByteSpan)> {
    let root = bare(node);
    let (mut asked, mut stack) = (Vec::new(), vec![root.clone()]);
    let test = |side: &SyntaxNode| {
        let is_test = side.kind() == K::IS_NULL_EXPRESSION && !has(side, K::NOT_KW);
        let of = is_test.then(|| side.children().next()).flatten();
        of.map(|of| at(&bare(&of)))
    };
    asked.extend(test(&root).map(|of| (within, of)));
    while let Some(part) = stack.pop() {
        if let Some(of) = denied(&part) {
            stack.push(bare(&of));
        } else if is_logic(&part) {
            let sides = chain(&part, part.kind());
            if part.kind() == K::AND_EXPRESSION {
                let here = if part == root { within } else { at(&part) };
                for side in &sides {
                    // `n IS NULL OR n IS NULL OR false` is `n IS NULL`.
                    let parts = match side.kind() {
                        K::OR_EXPRESSION => chain(side, K::OR_EXPRESSION),
                        _ => vec![side.clone()],
                    };
                    let is_one = |of: &SyntaxNode| of.kind() == K::BOOLEAN || test(of).is_some();
                    if parts.iter().all(is_one) {
                        asked.extend(parts.iter().filter_map(test).map(|of| (here, of)));
                    }
                }
            }
            stack.extend(sides);
        }
    }
    asked
}

/// The parts of a chain of one connective, in their order, whatever its parentheses. A
/// loop, since a chain may nest as deep as the parser reads.
// unproved(library): it walks `rowan` nodes
fn chain(node: &SyntaxNode, kind: K) -> Vec<SyntaxNode> {
    let mut out = Vec::new();
    let mut stack: Vec<SyntaxNode> = node.children().collect();
    stack.reverse();
    while let Some(part) = stack.pop() {
        let part = bare(&part);
        if part.kind() == kind {
            let first = stack.len();
            stack.extend(part.children());
            if let Some(more) = stack.get_mut(first..) {
                more.reverse();
            }
        } else {
            out.push(part);
        }
    }
    out
}

/// What a side of an `AND` or an `OR` tests, to find another that says the same or denies it.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each says another thing of the side"
)]
struct Test<'a> {
    /// The two that `==` or `!=` compares, or all that the side says.
    left: &'a [Word<'a>],
    right: &'a [Word<'a>],
    is_not: bool,
    /// Whether it is `==` or `!=`.
    is_equal: bool,
    /// Whether it compares with a constant: only then are two that deny each other false to the
    /// engine, and not `n == m` beside `n != m`.
    has_constant: bool,
    has_parameter: bool,
    /// The whole number that it compares `left` with, if it does: for `n + 1 == 3` it is 2.
    value: Option<i64>,
    /// The same as the query writes it: `n + 1` and 3.
    written: Option<(&'a [Word<'a>], i64)>,
    is_in: bool,
}

impl Test<'_> {
    /// Whether another tests the same. Of two that deny each other it says so only for `==`
    /// and `!=`, and never for a parameter, since two `?` are two values.
    // unproved(library): it compares tokens of the query
    fn is_of(&self, other: &Self) -> bool {
        let is_same = if self.value.is_some() || other.value.is_some() {
            alike(self.left, other.left) && self.value == other.value
        } else {
            alike(self.left, other.left) && alike(self.right, other.right)
                || self.is_equal && alike(self.left, other.right) && alike(self.right, other.left)
        };
        is_same
            && self.is_equal == other.is_equal
            && (self.is_equal || self.is_not == other.is_not)
            && !self.has_parameter
            && !other.has_parameter
    }
}

/// What a side of an `OR` takes `==` into before the engine solves a sum: what is compared, and
/// the least and the greatest value.
struct Taker<'a> {
    of: &'a [Word<'a>],
    least: i64,
    most: i64,
    /// Whether it is a bound or a `!=`, which take no `IN`.
    is_bound: bool,
}

/// Takes the values beside one: `n == 1` makes an `IN` with each other `n ==`, and `n != 1`
/// holds wherever they do.
// unproved(library): only the reader reads it
fn all_but<'a>(of: &'a [Word<'a>], value: i64, is_bound: bool) -> Vec<Taker<'a>> {
    let taker = |least, most| Taker {
        of,
        least,
        most,
        is_bound,
    };
    let under = value.checked_sub(1).map(|last| taker(i64::MIN, last));
    let over = value.checked_add(1).map(|first| taker(first, i64::MAX));
    under.into_iter().chain(over).collect()
}

/// Whether the engine takes the `n == 2` of two tests into another side of their `OR` before it
/// works out that the other, `n + 1 != 3`, denies it. Measured on 9.5.6.
// unproved(library): it compares tokens of the query
fn is_taken(one: &Test<'_>, other: &Test<'_>, takers: &[Taker<'_>]) -> bool {
    let (equal, other) = if one.is_not {
        (other, one)
    } else {
        (one, other)
    };
    let Some(((of, value), (denied, _))) = equal.written.zip(other.written) else {
        return false;
    };
    (equal.is_in || !alike(of, denied))
        && takers.iter().any(|taker| {
            alike(taker.of, of)
                && (taker.least..=taker.most).contains(&value)
                && !(taker.is_bound && equal.is_in)
        })
}

/// Whether two parts of a query say the same: the same words, or one number, as `2` and `2.0`.
// unproved(library): `std` reads the numbers
fn alike(one: &[Word<'_>], two: &[Word<'_>]) -> bool {
    let is_one_number = || match (one, two) {
        ([(K::NUMBER_LIT, one)], [(K::NUMBER_LIT, two)]) => {
            matches!((one.parse::<f64>(), two.parse::<f64>()), (Ok(one), Ok(two)) if one.total_cmp(&two).is_eq())
                && (one.parse::<i64>().is_err() || two.parse::<i64>().is_err())
        }
        _ => false,
    };
    one == two || is_one_number()
}

/// Whether a node is an `IN` with a null among its values, and not all of them.
// unproved(library): it reads a `rowan` node
fn lists_null(node: &SyntaxNode) -> bool {
    let mut values = node.children().skip(1).map(|of| bare(&of).kind());
    node.kind() == K::IN_EXPRESSION && values.any(|of| of == K::NULL)
}

/// The most sides of an `AND` or an `OR` that are compared with each other.
const MOST_SIDES: usize = 256;

/// A side of an `AND` or an `OR` beside a boolean list.
struct Part {
    of: Expr,
    /// The side and the column that it was made of, where the column is null.
    from: Option<(usize, usize)>,
}

/// The sides of an `AND` or an `OR` beside a boolean list, by their numbers.
struct Parts<'a> {
    reader: &'a Reader<'a>,
    sides: Vec<Part>,
    /// What the sides read or compare, by its number.
    things: RefCell<Vec<ByteSpan>>,
    /// Each side as the query writes it, also those of the same words.
    read: Vec<Expr>,
    /// What the sides ask for a null of, which the engine puts for the column in the others
    /// before it solves a sum in them, and where those are.
    asks_null: Vec<(ByteSpan, ByteSpan)>,
}

impl Parts<'_> {
    /// The number of a side; those of the same words have one.
    // unproved(library): it compares tokens of the query
    fn number(&mut self, of: Expr) -> usize {
        let words = self.reader.words(of.at);
        // Two `?` are two values.
        let is_same = |part: &Part| {
            part.from.is_none() && !part.of.has_parameter && self.reader.words(part.of.at) == words
        };
        let seen = self.sides.iter().position(is_same);
        seen.unwrap_or_else(|| {
            self.sides.push(Part { of, from: None });
            self.sides.len() - 1
        })
    }

    /// The number of a test of null; one that says the same has it too, also where only one of
    /// them is written with a `NOT` before it.
    // unproved(library): it compares tokens of the query
    fn null_test(&mut self, of: Expr) -> usize {
        let n = self.number(of);
        let role = self.kind(n);
        let is_same = |other: &usize| matches!(role, Role::IsNull(..)) && self.kind(*other) == role;
        (0..n).find(is_same).unwrap_or(n)
    }

    /// The number of what a side reads or compares; those of the same words have one.
    // unproved(library): it compares tokens of the query
    fn thing(&self, of: &Expr) -> usize {
        let words = self.reader.words(of.at);
        let mut things = self.things.borrow_mut();
        let seen = things.iter().position(|at| self.reader.words(*at) == words);
        seen.unwrap_or_else(|| {
            things.push(of.at);
            things.len() - 1
        })
    }
}

impl Told for Parts<'_> {
    // unproved(library): it compares tokens of the query
    fn kind(&self, side: usize) -> Role {
        let Some(part) = self.sides.get(side) else {
            return Role::Other;
        };
        let is_constant = |of: &Expr| !of.has_name;
        match &part.of.says {
            _ if is_null(&part.of, 0) => Role::Null,
            _ if part.of.has_parameter => Role::Other,
            _ if !part.of.has_name => Role::Literal,
            Says::Compare(op, left, right) => {
                let (of, op) = match (is_constant(left), is_constant(right)) {
                    (false, true) => (left, *op),
                    (true, false) => (right, turned(*op)),
                    _ => return Role::Other,
                };
                let how = match op {
                    Compare::Eq => Against::Same,
                    Compare::Ne => Against::Different,
                    Compare::Gt => Against::Above(false),
                    Compare::Ge => Against::Above(true),
                    Compare::Lt => Against::Below(false),
                    Compare::Le => Against::Below(true),
                };
                Role::Compared(self.thing(of), how)
            }
            Says::In(of, false, values) if values.iter().all(is_constant) => {
                Role::Among(self.thing(of))
            }
            Says::IsNull(of, is_not) if of.has_name => Role::IsNull(self.thing(of), !is_not),
            // `NOT n IS NULL`, which `Sides::Denied` tells from `n IS NOT NULL`.
            Says::Not(test) => match &test.says {
                Says::IsNull(of, is_not) if of.has_name => Role::IsNull(self.thing(of), *is_not),
                _ => Role::Other,
            },
            _ => Role::Other,
        }
    }

    // unproved(library): `std` reads the numbers
    fn order(&self, side: usize, other: usize) -> Option<Ordering> {
        let constant = |side: usize| match &self.sides.get(side)?.of.says {
            Says::Compare(_, left, right) => Some(if left.has_name { right } else { left }),
            _ => None,
        };
        let number = |of: &Expr| match &of.says {
            Says::Number(number) => number.parse::<f64>().ok(),
            Says::Minus(of) => match &of.says {
                Says::Number(number) => number.parse::<f64>().ok().map(|n| -n),
                _ => None,
            },
            _ => None,
        };
        let (one, two) = (constant(side)?, constant(other)?);
        match (&one.says, &two.says) {
            (Says::Text(Some(one)), Says::Text(Some(two))) if one == two => Some(Ordering::Equal),
            (Says::Bool(one), Says::Bool(two)) => Some(one.cmp(two)),
            _ => number(one)?.partial_cmp(&number(two)?),
        }
    }

    // unproved(library): it compares tokens of the query
    fn of_null(&mut self, side: usize, column: usize) -> Option<usize> {
        let from = Some((side, column));
        if let Some(seen) = self.sides.iter().position(|part| part.from == from) {
            return Some(seen);
        }
        let name = *self.things.borrow().get(column)?;
        let mut of = self.sides.get(side)?.of.clone();
        if !self.reader.make_null(&mut of, self.reader.words(name)) {
            return None;
        }
        self.sides.push(Part { of, from });
        Some(self.sides.len() - 1)
    }
}

/// The comparison with its sides the other way round.
// unproved(library): only the reader reads it
fn turned(of: Compare) -> Compare {
    match of {
        Compare::Lt => Compare::Gt,
        Compare::Le => Compare::Ge,
        Compare::Gt => Compare::Lt,
        Compare::Ge => Compare::Le,
        same => same,
    }
}

/// How many tests for null of one column have no rule.
const MANY: usize = 3;

/// A test for null in a condition.
struct NullTest {
    /// Whether it says `NOT NULL`, and whether a `NOT` stands before it.
    says: (bool, bool),
    /// The same by every `NOT` around it: that is what `NOT (n IS NULL AND m IS NULL)` has once
    /// the engine dropped a side.
    all_say: (bool, bool),
    /// The nearest `AND` or `OR` around it, in [`Logic`]s.
    logic: usize,
    /// For how many it counts: beside `NOT (NOT n IS NULL)` or a constant two tests have no rule.
    counts: usize,
}

/// An `AND` or an `OR` around the tests for null of some conditions, or what is around them all.
struct Logic {
    /// The next one around it, and how many there are.
    around: usize,
    depth: usize,
    is_and: bool,
    /// How many `NOT`s are around it.
    nots: usize,
}

impl NullTest {
    /// Whether two of them may say the same in two spellings.
    fn are_mixed(all: &[Self]) -> bool {
        let is_there = |of: fn(&Self) -> (bool, bool), says| all.iter().any(|one| of(one) == says);
        let is_mixed = |of| {
            is_there(of, (true, true)) && is_there(of, (false, false))
                || is_there(of, (true, false)) && is_there(of, (false, true))
        };
        is_mixed(|one: &Self| one.says) || is_mixed(|one: &Self| one.all_say)
    }

    /// Whether another says the same in the other spelling.
    fn is_otherwise(&self, other: &Self) -> bool {
        let is_it = |one: (bool, bool), two: (bool, bool)| one.0 != two.0 && one.1 != two.1;
        is_it(self.says, other.says) || is_it(self.all_say, other.all_say)
    }

    /// Whether the two have to hold together: what is nearest around both is an `AND`, or an `OR`
    /// with an odd number of `NOT`s around it, which is as good as an `AND`.
    fn meets(&self, other: &Self, all: &[Logic]) -> bool {
        let (mut one, mut two) = (self.logic, other.logic);
        while one != two {
            let (Some(left), Some(right)) = (all.get(one), all.get(two)) else {
                return true;
            };
            if left.depth >= right.depth {
                one = left.around;
            }
            if right.depth >= left.depth {
                two = right.around;
            }
        }
        all.get(one).is_none_or(|of| of.is_and || of.nots % 2 == 1)
    }
}

/// The sides of a condition that all have to hold, or the condition when it is no `AND`.
// unproved(library): it walks a `rowan` node
fn each_of(condition: &SyntaxNode) -> Vec<SyntaxNode> {
    let of = bare(condition);
    match of.kind() {
        K::AND_EXPRESSION => chain(&of, K::AND_EXPRESSION),
        _ => vec![of],
    }
}

/// Whether a part of a condition is made of `true` and `false` only, and not too deep.
// unproved(library): it walks a `rowan` node
fn is_constant(of: &SyntaxNode, depth: usize) -> bool {
    let of = bare(of);
    match of.kind() {
        K::BOOLEAN => true,
        K::NOT_EXPRESSION | K::AND_EXPRESSION | K::OR_EXPRESSION | K::COMPARISON => {
            // The last first: a long `AND` is nested to the left.
            let sides: Vec<SyntaxNode> = of.children().collect();
            depth < 8 && sides.iter().rev().all(|of| is_constant(of, depth + 1))
        }
        _ => false,
    }
}

/// The condition after the `WHERE` of a field of a `STATS`.
// unproved(library): it walks a `rowan` node
fn own_condition(field: &SyntaxNode) -> Option<SyntaxNode> {
    let parts = field.children_with_tokens();
    let mut after = parts.skip_while(|of| of.kind() != K::WHERE_KW);
    after.find_map(|of| of.as_node().cloned())
}

/// By the words of a column that an `EVAL` sets, each place where it does, what it is from there on,
/// and whether that is a copy: the words of the first column, or after a `=` its own.
type Copies<'a> = BTreeMap<Vec<&'a str>, Vec<(usize, Vec<&'a str>, bool)>>;

/// What a column is at a place, where an `EVAL` set it.
// unproved(library): `slice::partition_point`
fn first_at<'c, 'a>(
    copies: &'c Copies<'a>,
    column: &Vec<&'a str>,
    place: usize,
) -> Option<(&'c Vec<&'a str>, bool)> {
    let all = copies.get(column)?;
    let last = all.partition_point(|(from, ..)| *from <= place);
    let (_, first, is_copy) = all.get(last.checked_sub(1)?)?;
    Some((first, *is_copy))
}

/// A token of the query, a keyword in one case.
type Word<'a> = (K, &'a str);

/// The functions that the engine takes for a null where an argument is one, before it reads a
/// row. Measured on 9.5.6, each as `f(null) == 1`.
pub(crate) const NULL_OF_NULL: [&str; 47] = [
    "abs",
    "bit_length",
    "byte_length",
    "ceil",
    "cidr_match",
    "concat",
    "contains",
    "date_diff",
    "date_extract",
    "date_format",
    "date_parse",
    "date_trunc",
    "ends_with",
    "floor",
    "hash",
    "left",
    "length",
    "locate",
    "ltrim",
    "md5",
    "mv_concat",
    "mv_count",
    "mv_dedupe",
    "mv_first",
    "mv_last",
    "mv_max",
    "mv_min",
    "pow",
    "repeat",
    "replace",
    "reverse",
    "right",
    "round",
    "rtrim",
    "split",
    "starts_with",
    "substring",
    "to_boolean",
    "to_datetime",
    "to_double",
    "to_integer",
    "to_ip",
    "to_long",
    "to_lower",
    "to_string",
    "to_upper",
    "trim",
];

/// Whether an expression is null as the query writes it (`FoldNull.java`).
// unproved(library): only the reader reads it
fn is_null(of: &Expr, depth: usize) -> bool {
    let is_null = |of: &Expr| depth < DEEPEST && is_null(of, depth + 1);
    match &of.says {
        Says::Null => true,
        Says::Minus(of) | Says::Not(of) | Says::Cast(of, _) => is_null(of),
        Says::In(of, _, values) => is_null(of) || values.iter().all(is_null),
        Says::Call(call) => {
            NULL_OF_NULL.contains(&call.name.as_str()) && call.args.iter().any(is_null)
        }
        Says::Chain(first, rest) => is_null(first) || rest.iter().any(|(_, of)| is_null(of)),
        Says::Compare(_, left, right) => is_null(left) || is_null(right),
        Says::Like(like) => is_null(&like.of),
        _ => false,
    }
}

/// Makes `n NOT IN (1, null)` a test of null, which is null: so it is to Elasticsearch whatever
/// `n` is, also where `n == 1`. Measured on 9.5.6.
// unproved(library): only the reader reads it
fn null_beside_null(of: &mut Expr, values: &[Expr]) {
    if values.iter().any(|value| is_null(value, 0)) {
        *of = made(of.at, Says::Null);
    }
}

/// Takes the nulls from the `IN`s of a condition that the index answers: it looks for the other
/// values, so `n IN (1, null)` is false there for any other `n`, and not null. Only the whole
/// condition is asked of it, or nothing: not one with a function, two columns or a bare boolean
/// column in it. Measured on 9.5.6.
// unproved(library): only the reader reads it
fn asked_of_index(of: &mut Expr, computed: &[String], constants: &Constants) {
    // An `IN` by itself finds the same rows either way.
    let is_alone = matches!(of.says, Says::In(..)) || constants.tell(of) && constants.is_alone(of);
    if !is_alone && is_in_index(of, computed, constants, 0) {
        without_listed_nulls(of, constants);
    }
}

/// Whether a column holds texts that the index has only the words of, so that the engine reads
/// each. The query doesn't say so: a column is taken to hold keywords unless ECS says otherwise.
// unproved(library): it searches the catalog
fn is_text(name: &str) -> bool {
    let ty = opentide_ecs::field_type(name).map(|(_, ty)| ty);
    matches!(ty, Some("text" | "match_only_text"))
}

/// Whether the index can answer a condition.
// unproved(library): only the reader reads it
fn is_in_index(of: &Expr, computed: &[String], constants: &Constants, depth: usize) -> bool {
    // The engine has worked that out.
    if constants.is_told(of) {
        return true;
    }
    let is_stored =
        |of: &Expr| matches!(&of.says, Says::Name(Some(name)) if !computed.contains(name));
    let is_column =
        |of: &Expr| is_stored(of) && !matches!(&of.says, Says::Name(Some(name)) if is_text(name));
    let is_in_case = |of: &Expr| match &of.says {
        Says::Call(call) if matches!(call.name.as_str(), "to_lower" | "to_upper") => {
            call.args.iter().all(is_column)
        }
        _ => false,
    };
    // `TO_LOWER(k) == "A"` holds nowhere, and the index is not asked.
    let can_be = |of: &Expr, text: &Expr| match (&of.says, &text.says) {
        (Says::Call(call), Says::Text(Some(text))) if call.name == "to_lower" => {
            text.to_lowercase() == *text
        }
        (Says::Call(call), Says::Text(Some(text))) if call.name == "to_upper" => {
            text.to_uppercase() == *text
        }
        _ => true,
    };
    let is_constant = |of: &Expr| !of.has_name && !of.has_parameter || constants.is_told(of);
    let is_in_index =
        |of: &Expr| depth < DEEPEST && is_in_index(of, computed, constants, depth + 1);
    match &of.says {
        Says::All(parts) | Says::Any(parts) => parts.iter().all(is_in_index),
        Says::Not(of) => is_in_index(of),
        // `(n == 1 AND m == 2) == false` is a `NOT`.
        Says::Compare(Compare::Eq | Compare::Ne, of, value)
        | Says::Compare(Compare::Eq | Compare::Ne, value, of)
            if matches!(value.says, Says::Bool(_)) && !is_column(of) =>
        {
            is_in_index(of)
        }
        Says::Null => true,
        Says::Compare(op @ (Compare::Eq | Compare::Ne), left, right)
            if is_in_case(left) && is_constant(right) || is_constant(left) && is_in_case(right) =>
        {
            *op == Compare::Ne || can_be(left, right) && can_be(right, left)
        }
        Says::Compare(_, left, right) => {
            is_column(left) && is_constant(right)
                || is_constant(left) && is_column(right)
                || solved(of).is_some_and(|of| is_in_index(&of))
        }
        Says::In(of, _, values) => is_column(of) && values.iter().all(is_constant),
        Says::IsNull(of, _) => is_column(of),
        Says::Like(like) => {
            is_column(&like.of)
                || is_in_case(&like.of) && like.patterns.iter().all(|text| can_be(&like.of, text))
        }
        // The words of a text are in the index too.
        Says::Match(field, _) => is_stored(field),
        Says::Call(call) => match (call.name.as_str(), call.args.as_slice()) {
            ("starts_with" | "ends_with" | "contains", [of, part]) => {
                is_column(of) && is_constant(part)
            }
            ("match" | "match_phrase", [field, ..]) => is_stored(field),
            ("kql" | "qstr", _) => true,
            _ => false,
        },
        _ => false,
    }
}

/// An expression without the nulls that an `IN` in it lists beside other values.
// unproved(library): only the reader reads it
fn without_listed_nulls(of: &mut Expr, constants: &Constants) {
    if constants.is_told(of) {
        return;
    }
    let without = |of: &mut Expr| without_listed_nulls(of, constants);
    match &mut of.says {
        Says::All(parts) | Says::Any(parts) => parts.iter_mut().for_each(without),
        Says::Not(of) => without(of),
        Says::Compare(Compare::Eq | Compare::Ne, of, value)
        | Says::Compare(Compare::Eq | Compare::Ne, value, of)
            if matches!(value.says, Says::Bool(_)) =>
        {
            without(of);
        }
        Says::In(_, false, values) if values.iter().any(|value| !is_null(value, 0)) => {
            values.retain(|value| !is_null(value, 0));
            // One value is a `==` to the translation, which looks for another that it excludes.
            // The engine has an `IN` with a null there, and looks for none.
            if let [value] = values.as_slice() {
                values.push(value.clone());
            }
        }
        _ => {}
    }
}

/// What denies an expression.
// unproved(library): only the reader reads it
fn denying(of: Expr) -> Expr {
    let says = match &of.says {
        Says::Compare(op, left, right) => {
            let op = match op {
                Compare::Eq => Compare::Ne,
                Compare::Ne => Compare::Eq,
                Compare::Lt => Compare::Ge,
                Compare::Le => Compare::Gt,
                Compare::Gt => Compare::Le,
                Compare::Ge => Compare::Lt,
            };
            Some(Says::Compare(op, left.clone(), right.clone()))
        }
        _ => None,
    };
    let says = says.unwrap_or_else(|| Says::Not(Box::new(of.clone())));
    Expr { says, ..of }
}

/// Whether an expression is a comparison to the engine only once it is simplified.
// unproved(library): only the reader reads it
fn is_wrapped(says: &Says) -> bool {
    matches!(says, Says::Not(_) | Says::Any(_) | Says::All(_))
}

/// The comparison that Elasticsearch writes for a `NOT` before another. It leaves a `NOT` as it
/// is before `<`, `<=`, `>` and `>=`.
// unproved(library): only the reader reads it
fn negated(of: Compare) -> Option<Compare> {
    match of {
        Compare::Eq => Some(Compare::Ne),
        Compare::Ne => Some(Compare::Eq),
        _ => None,
    }
}

/// Whether a node is an `AND` or an `OR`.
// unproved(library): it reads a `rowan` node
fn is_logic(node: &SyntaxNode) -> bool {
    matches!(node.kind(), K::AND_EXPRESSION | K::OR_EXPRESSION)
}

/// Each side of an `AND` or an `OR` that is none of both, also of those inside it, and where
/// each `AND`, `OR` and `NOT` is that they are sides of.
// unproved(library): it walks `rowan` nodes
fn every_side(node: &SyntaxNode) -> (Vec<SyntaxNode>, Vec<ByteSpan>) {
    let (mut out, mut around) = (Vec::new(), Vec::new());
    let mut stack = vec![node.clone()];
    while let Some(part) = stack.pop() {
        let part = bare(&part);
        let under = denied(&part);
        if is_logic(&part) {
            around.push(at(&part));
            stack.extend(part.children());
        } else if let Some(of) = under {
            around.push(at(&part));
            stack.push(of);
        } else {
            out.push(part);
        }
    }
    (out, around)
}

/// Whether no field after one of these has its name, for which that one is dropped.
// unproved(library): only the reader reads it
fn is_live(gives: &[Field], n: usize) -> bool {
    let later = gives.get(n + 1..).unwrap_or_default();
    let name = gives.get(n).map(|field| &field.name);
    !matches!(name, Some(Title::Name(_))) || !later.iter().any(|of| Some(&of.name) == name)
}

/// Whether an expression is one aggregate.
// unproved(library): only the reader reads it
fn is_aggregate(of: &Expr) -> bool {
    matches!(&of.says, Says::Call(call) if matches!(call.kind, Kind::Aggregate))
}

/// The parts of a condition that all have to hold.
// unproved(library): it walks `rowan` nodes
fn conditions(of: &SyntaxNode) -> Vec<SyntaxNode> {
    let of = bare(of);
    if of.kind() == K::AND_EXPRESSION {
        chain(&of, K::AND_EXPRESSION)
    } else {
        vec![of]
    }
}

/// The commands before one, the last first, if they are at most `left`. A branch of a `FORK` goes
/// on from the commands before the `FORK`.
// unproved(library): it walks `rowan` nodes
fn commands_before(command: &SyntaxNode, left: &mut usize) -> Option<Vec<SyntaxNode>> {
    let (mut first, mut before) = (command.clone(), Vec::new());
    loop {
        while let Some(one) = first.prev_sibling() {
            *left = left.checked_sub(1)?;
            before.push(one.clone());
            first = one;
        }
        if before.last().unwrap_or(command).kind() == K::FROM_COMMAND {
            break;
        }
        let Some(fork) = first.ancestors().find(|of| of.kind() == K::FORK_COMMAND) else {
            break;
        };
        first = fork;
    }
    Some(before)
}

/// The names of columns in a node, but for those in a subquery, which has columns of its own.
// unproved(library): it walks a `rowan` node
fn own_names(node: &SyntaxNode) -> Vec<SyntaxNode> {
    let (mut names, mut stack) = (Vec::new(), vec![node.clone()]);
    while let Some(of) = stack.pop() {
        if of.kind() == K::QUALIFIED_NAME {
            names.push(of);
        } else if !of.children().any(|of| of.kind() == K::FROM_COMMAND) {
            stack.extend(of.children());
        }
    }
    names
}

/// A `WHERE` that the engine makes one of with others.
struct Together {
    condition: SyntaxNode,
    /// The columns it reads that are put before the commands between them, and whether it tests
    /// each for a null.
    names: Vec<(ByteSpan, bool)>,
    /// Those that are computed between them: a side of its `AND` that reads one stays.
    computed: Vec<ByteSpan>,
    /// Whether an `INLINE STATS` is between it and the last: its rows are still those that the
    /// aggregates are of, so it stays, and what is left of it holds after them too.
    is_counted: bool,
}

/// The sides of an `AND` that are put beside the other conditions, and those that stay since they
/// read a column computed in between.
// unproved(library): only the reader reads it
fn parted(of: &Sides, run: &[Together], told: &[Part]) -> (Vec<Sides>, Vec<Sides>) {
    let (mut go, mut stay) = (Vec::new(), Vec::new());
    let mut stack = vec![of];
    while let Some(side) = stack.pop() {
        let mut numbers = Vec::new();
        side.numbers(&mut numbers);
        let stays = numbers.iter().filter_map(|n| told.get(*n)).any(|part| {
            let within = |at: &ByteSpan| part.of.at.start <= at.start && at.end <= part.of.at.end;
            run.iter().flat_map(|one| &one.computed).any(within)
        });
        match side {
            _ if !stays => go.push(side.clone()),
            Sides::Two(true, one, other) | Sides::Taken(_, _, true, one, other) => {
                stack.extend([&**other, &**one]);
            }
            _ => stay.push(side.clone()),
        }
    }
    (go, stay)
}

/// From the first of some conditions to the end of the last.
// unproved(library): it reads `rowan` nodes
fn written_at(run: &[Together]) -> ByteSpan {
    let start = run.first().map_or(0, |of| at(&of.condition).start);
    let end = run.last().map_or(start, |of| at(&of.condition).end);
    ByteSpan::new(start, end)
}

/// What a `NOT` stands before.
// unproved(library): it walks a `rowan` node
fn denied(node: &SyntaxNode) -> Option<SyntaxNode> {
    let of = (node.kind() == K::NOT_EXPRESSION).then(|| node.children().next())?;
    of.map(|of| bare(&of))
}

/// What stands behind each `NOT` before a node, and whether they deny it.
// unproved(library): it walks a `rowan` node
fn plainly(node: &SyntaxNode) -> (SyntaxNode, bool) {
    let (mut of, mut is_not) = (bare(node), false);
    while let Some(next) = denied(&of) {
        (of, is_not) = (next, !is_not);
    }
    (of, is_not)
}

/// Whether a node is a sum, a product or a `-a`.
// unproved(library): it reads a `rowan` node
fn is_sum(node: &SyntaxNode) -> bool {
    node.kind() == K::BINARY_EXPRESSION
        || node.kind() == K::UNARY_EXPRESSION
            && !matches!(
                node.children().next().map(|of| bare(&of).kind()),
                Some(K::NUMBER)
            )
}

/// Whether an expression can be taken for whole numbers, whose sums the engine solves, and not
/// those of a `double`. The query doesn't say the type of a column: one is taken to be whole
/// unless ECS says otherwise.
// unproved(library): it searches the catalog
fn is_whole(of: &Expr) -> bool {
    match &of.says {
        Says::Name(Some(name)) => {
            let ty = opentide_ecs::field_type(name).map(|(_, ty)| ty);
            !matches!(ty, Some("double" | "float" | "half_float" | "scaled_float"))
        }
        Says::Call(call) if call.name == "abs" => call.args.iter().all(is_whole),
        Says::Call(call) => call.name == "length",
        _ => false,
    }
}

/// A whole number as the query writes it, with a `-` before it or without.
// unproved(library): `std` reads the number
fn whole(of: &Expr) -> Option<i64> {
    match &of.says {
        Says::Number(written) => written.parse().ok(),
        Says::Minus(of) => match &of.says {
            Says::Number(written) => written.parse::<i64>().ok()?.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

/// `n == 2` for `n + 1 == 3`, as the engine writes a comparison of a sum or a product with
/// whole numbers (`SimplifyComparisonsArithmetics.java`); it leaves `n * 2 == 5` and a number
/// with a point. Measured on 9.5.6. Of a column of `double`s it leaves a sum too; that the
/// column has whole numbers is taken for granted. None for any other.
// unproved(pending #5242)
fn solved(of: &Expr) -> Option<Expr> {
    let Says::Compare(op, left, right) = &of.says else {
        return None;
    };
    let (mut op, mut side, mut value): (_, &Expr, _) = match (whole(left), whole(right)) {
        (None, Some(value)) => (*op, left, value),
        (Some(value), None) => (turned(*op), right, value),
        _ => return None,
    };
    let mut is_sum = false;
    loop {
        side = match &side.says {
            Says::Minus(of) => {
                (op, value) = (turned(op), value.checked_neg()?);
                of
            }
            Says::Chain(first, rest) => {
                let places = std::iter::once((Sign::Plus, &**first));
                let places = places.chain(rest.iter().map(|(sign, of)| (*sign, of)));
                let (mut open, mut numbers) = (None, Vec::new());
                for (sign, of) in places {
                    match whole(of) {
                        Some(number) => numbers.push((sign, number)),
                        None if open.is_none() => open = Some((sign, of)),
                        None => return None,
                    }
                }
                let (place, of) = open?;
                let is_product = rest.iter().all(|(sign, _)| *sign == Sign::Times);
                let adds = |sign: &Sign| matches!(sign, Sign::Plus | Sign::Minus);
                if is_product {
                    for (_, number) in numbers {
                        if number == 0 || value.checked_rem(number)? != 0 {
                            return None;
                        }
                        value = value.checked_div(number)?;
                        if number < 0 {
                            op = turned(op);
                        }
                    }
                } else if rest.iter().all(|(sign, _)| adds(sign)) {
                    for (sign, number) in numbers {
                        value = match sign {
                            Sign::Minus => value.checked_add(number)?,
                            _ => value.checked_sub(number)?,
                        };
                    }
                    if place == Sign::Minus {
                        (op, value) = (turned(op), value.checked_neg()?);
                    }
                } else {
                    return None;
                }
                of
            }
            _ if is_sum && is_whole(side) => break,
            _ => return None,
        };
        is_sum = true;
    }
    let number = made(of.at, Says::Number(value.unsigned_abs().to_string()));
    let number = if value < 0 {
        made(of.at, Says::Minus(Box::new(number)))
    } else {
        number
    };
    let says = Says::Compare(op, Box::new(side.clone()), Box::new(number));
    Some(Expr { says, ..of.clone() })
}

/// The name of a command in the catalogue.
// unproved(library): it walks a `rowan` node
fn called(command: &SyntaxNode) -> String {
    if command.kind() == K::INLINE_STATS_COMMAND {
        return "inline stats".to_owned();
    }
    let first = command
        .children_with_tokens()
        .next()
        .map(|t| t.to_string().to_ascii_lowercase())
        .unwrap_or_default();
    if command.kind() == K::JOIN_COMMAND {
        format!("{first} join")
    } else {
        first
    }
}

/// The operator of a comparison.
// unproved(library): it walks a `rowan` node
fn compares(node: &SyntaxNode) -> Compare {
    node.children_with_tokens()
        .find_map(|t| match t.kind() {
            K::EQ_EQ => Some(Compare::Eq),
            K::NOT_EQ => Some(Compare::Ne),
            K::LT => Some(Compare::Lt),
            K::LT_EQ => Some(Compare::Le),
            K::GT => Some(Compare::Gt),
            K::GT_EQ => Some(Compare::Ge),
            _ => None,
        })
        .unwrap_or(Compare::Eq)
}

/// The tree of one query, and where some of its nodes start.
struct Reader<'q> {
    /// The query.
    source: &'q str,
    /// Where each parameter is, in the order of the text.
    parameters: Vec<usize>,
    /// Where each name of a column is.
    columns: Vec<usize>,
    /// Where each of [`Query::names`] is.
    named: Vec<usize>,
    /// The tokens of the query without its spaces and comments, and where each starts.
    words: Vec<Word<'q>>,
    starts: Vec<usize>,
    /// Whether a `SORT` or a `STATS` is anywhere in the query.
    is_ordered: bool,
    /// Whether what is read is in the condition of a `WHERE`, also in a function there.
    is_where: Cell<bool>,
    /// Whether what is read is worked out for an aggregate, and not by the query itself
    /// ([`Reader::inside`]).
    is_inside: Cell<bool>,
    /// [`Query::simplified`] and [`Query::dropped`], so far.
    simplified: RefCell<Vec<ByteSpan>>,
    dropped: RefCell<Vec<ByteSpan>>,
    /// Sides that were read to look at their `AND` or `OR`, which stays as it is: each is
    /// taken from here, and not read again with all that is in it.
    seen: RefCell<BTreeMap<(usize, usize), Expr>>,
    /// Conditions of `WHERE`s that the engine makes one of, by their places: what is left of
    /// each.
    together: RefCell<BTreeMap<(usize, usize), Expr>>,
    /// Conditions that only the engine can answer, by their places: the text it is asked by.
    unsaid: RefCell<BTreeMap<(usize, usize), ByteSpan>>,
    /// The columns that an `EVAL` makes a copy of another: `z = n`.
    copies: Copies<'q>,
}

impl<'q> Reader<'q> {
    /// Adds a token to the words. A name in backquotes is the words of the name without them:
    /// `` `a.b` `` is `a.b` to the engine.
    // unproved(library): it splits a text
    fn take_word(&mut self, kind: K, text: &'q str, start: usize) {
        let plain = text
            .strip_prefix('`')
            .and_then(|text| text.strip_suffix('`'))
            .filter(|name| kind == K::QUOTED_IDENT && !name.contains('`'));
        let Some(name) = plain else {
            self.words.push((kind, text));
            self.starts.push(start);
            return;
        };
        let mut start = start;
        for (n, part) in name.split('.').enumerate() {
            if n > 0 {
                self.words.push((K::DOT, "."));
                self.starts.push(start);
                start += 1;
            }
            self.words.push((K::IDENT, part));
            self.starts.push(start);
            start += part.len();
        }
    }

    /// Gives a column that a `RENAME` names anew the words of its first name in each `WHERE`
    /// after it, which the engine puts before the `RENAME`: two that ask for one column are of
    /// one column then, as `WHERE m IS NULL | RENAME m AS z | WHERE NOT (z == 1 AND n == 2)`.
    // unproved(library): it walks `rowan` nodes
    fn take_renames(&mut self, query: &SyntaxNode) {
        let renames = query.descendants();
        let renames = renames.filter(|of| of.kind() == K::RENAME_COMMAND);
        let mut pipelines: Vec<SyntaxNode> = renames.filter_map(|of| of.parent()).collect();
        pipelines.dedup();
        for pipeline in pipelines {
            // What a column was called first, and the words of that.
            let mut firsts: BTreeMap<String, (String, Vec<Word<'q>>)> = BTreeMap::new();
            for command in pipeline.children() {
                match command.kind() {
                    K::WHERE_COMMAND | K::STATS_COMMAND if !firsts.is_empty() => {
                        let is_stats = command.kind() == K::STATS_COMMAND;
                        let own = command.children().filter_map(|of| own_condition(&of));
                        let conditions = if is_stats {
                            own.collect()
                        } else {
                            vec![command.clone()]
                        };
                        for of in conditions.iter().flat_map(own_names) {
                            let first = self.name(&of).and_then(|name| firsts.get(&name));
                            if let Some((_, words)) = first {
                                let place = self.place(at(&of));
                                // As many as the first name has: `a.b` is three.
                                let starts = words.iter().map(|_| at(&of).start);
                                self.starts.splice(place.clone(), starts);
                                self.words.splice(place, words.iter().copied());
                            }
                        }
                        if is_stats {
                            firsts.clear();
                        }
                    }
                    K::RENAME_COMMAND => {
                        for clause in self.renames(&command) {
                            let Some((from, to)) = clause.names else {
                                firsts.clear();
                                continue;
                            };
                            let first = firsts.remove(&from).or_else(|| {
                                let words = self.words.get(self.place(clause.at))?;
                                let mut runs = words.windows(from.split('.').count() * 2 - 1);
                                let is_it = |run: &&[Word<'_>]| {
                                    run.iter().map(|(_, text)| *text).collect::<String>() == from
                                };
                                // A name is another kind of token in a `RENAME`.
                                let plain = |(_, text): &Word<'q>| match *text {
                                    "." => (K::DOT, "."),
                                    text => (K::IDENT, text),
                                };
                                let words = runs.find(is_it)?.iter().map(plain).collect();
                                Some((from, words))
                            });
                            firsts.remove(&to);
                            firsts.extend(first.map(|first| (to, first)));
                        }
                    }
                    _ => {
                        // A column of the old name again is another one.
                        let mut sets = Vec::new();
                        if self.leaves_rows(&command, &mut sets).is_none() {
                            firsts.clear();
                        }
                        firsts.retain(|to, (from, _)| !sets.contains(to) && !sets.contains(from));
                    }
                }
            }
        }
    }

    /// Which words stand at a place.
    // unproved(library): `slice::partition_point`
    fn place(&self, at: ByteSpan) -> Range<usize> {
        let first = self.starts.partition_point(|start| *start < at.start);
        first..self.starts.partition_point(|start| *start < at.end)
    }

    /// What each column is that an `EVAL` sets, from there on.
    // unproved(library): it walks `rowan` nodes
    fn copied(&self, query: &SyntaxNode) -> Copies<'q> {
        let mut all = Copies::new();
        let evals = query.descendants();
        for command in evals.filter(|of| of.kind() == K::EVAL_COMMAND) {
            for field in command.children() {
                let mut parts = field.children().map(|of| bare(&of));
                let (Some(to), Some(from)) = (parts.next(), parts.next()) else {
                    continue;
                };
                let words = |of: &SyntaxNode| -> Vec<&'q str> {
                    let words = self.words.get(self.place(at(of))).unwrap_or_default();
                    words.iter().map(|(_, text)| *text).collect()
                };
                let (to, own) = (words(&to), words(&from));
                let is_copy = has(&field, K::EQ) && from.kind() == K::QUALIFIED_NAME;
                let first = match first_at(&all, &own, at(&from).start) {
                    _ if !is_copy => ["="].into_iter().chain(to.iter().copied()).collect(),
                    Some((first, _)) => first.clone(),
                    None => own,
                };
                let is_copy = is_copy && first != to;
                all.entry(to)
                    .or_default()
                    .push((at(&field).end, first, is_copy));
            }
        }
        all
    }
}

impl Reader<'_> {
    /// The text of a node.
    // unproved(library): it reads a `rowan` node
    fn text(&self, node: &SyntaxNode) -> &str {
        let at = at(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    /// A dotted name with its backquotes read; `None` for one with a parameter or a
    /// comment in it.
    fn name(&self, node: &SyntaxNode) -> Option<String> {
        crate::columns::qualified_of(node, self.source)
    }

    /// The commands of a query, of a subquery or of a branch.
    // unproved(library): it walks a `rowan` node
    fn pipeline(&self, node: &SyntaxNode, depth: usize) -> Pipeline {
        let steps = if depth > DEEPEST {
            vec![Step {
                at: at(node),
                does: Does::Deep,
                names: self.within(at(node)),
            }]
        } else {
            self.put_together(node, depth);
            node.children()
                .map(|command| Step {
                    at: at(&command),
                    does: self.does(&command, depth),
                    names: self.within(at(&command)),
                })
                .collect()
        };
        Pipeline {
            at: at(node),
            steps,
        }
    }

    /// Which of [`Query::names`] a part of the text writes.
    // unproved(pending #5242)
    fn within(&self, at: ByteSpan) -> (usize, usize) {
        let from = self.named.partition_point(|place| *place < at.start);
        let to = self.named.partition_point(|place| *place < at.end);
        (from, to)
    }

    // unproved(library): it walks a `rowan` node
    fn does(&self, command: &SyntaxNode, depth: usize) -> Does {
        match command.kind() {
            K::FROM_COMMAND | K::TS_COMMAND => Does::From(self.from(command, depth)),
            K::ROW_COMMAND => Does::Row(self.fields(command, false, depth)),
            K::WHERE_COMMAND => match command.children().next() {
                Some(condition) => Does::Where(self.condition(&condition, depth)),
                None => self.other(command, depth),
            },
            K::EVAL_COMMAND => Does::Eval(self.fields(command, false, depth)),
            K::KEEP_COMMAND => Does::Keep(self.patterns(command)),
            K::DROP_COMMAND => Does::Drop(self.patterns(command)),
            K::RENAME_COMMAND => Does::Rename(self.renames(command)),
            K::SORT_COMMAND => Does::Sort(self.keys(command, depth)),
            K::LIMIT_COMMAND => {
                let mut parts = command.children().map(|n| self.expr(&n, depth));
                match parts.next() {
                    Some(count) => Does::Limit(count, parts.collect()),
                    None => self.other(command, depth),
                }
            }
            K::STATS_COMMAND | K::INLINE_STATS_COMMAND => {
                let by = self.fields(command, true, depth);
                let gives = self.aggregates(command, by.is_empty(), depth);
                Does::Stats(Stats {
                    is_inline: command.kind() == K::INLINE_STATS_COMMAND,
                    gives,
                    by,
                })
            }
            K::MV_EXPAND_COMMAND => match command.children().next() {
                Some(column) => Does::Expand(self.expr(&column, depth)),
                None => self.other(command, depth),
            },
            K::GROK_COMMAND => self.grok(command, depth),
            K::FORK_COMMAND => Does::Fork(
                command
                    .children()
                    .map(|branch| self.pipeline(&branch, depth + BRANCH))
                    .collect(),
            ),
            K::JOIN_COMMAND => Does::Join(self.join(command, depth)),
            K::DEDUP_COMMAND => Does::Dedup,
            _ => self.other(command, depth),
        }
    }

    // unproved(library): it walks a `rowan` node
    fn from(&self, command: &SyntaxNode, depth: usize) -> Source {
        let mut indices = Vec::new();
        let mut metadata = Vec::new();
        let mut subqueries = Vec::new();
        for node in command.children() {
            match node.kind() {
                K::INDEX_PATTERN => {
                    let raw = self.text(&node);
                    match crate::check::string_value(raw) {
                        // A blank one stays: Elasticsearch refuses the query for it.
                        Some(of) => indices.extend(of.split(',').map(|n| n.trim().to_owned())),
                        None => indices.push(raw.to_owned()),
                    }
                }
                K::METADATA => {
                    metadata.extend(node.children().map(|n| self.text(&n).to_owned()));
                }
                K::SOURCE_SUBQUERY => subqueries.push(self.pipeline(&node, depth + BRANCH)),
                _ => {}
            }
        }
        // One subquery alone is read as it is.
        if subqueries.len() + usize::from(!indices.is_empty()) > 1 {
            subqueries.iter_mut().for_each(bound_sort);
        }
        Source {
            indices,
            is_series: command.kind() == K::TS_COMMAND,
            metadata,
            subqueries,
        }
    }

    /// The fields of a command: before `BY`, or after it.
    // unproved(library): it walks a `rowan` node
    fn fields(&self, command: &SyntaxNode, keys: bool, depth: usize) -> Vec<Field> {
        let mut by = false;
        let mut out = Vec::new();
        for part in command.children_with_tokens() {
            match part.as_node() {
                Some(node) if by == keys => out.push(self.field(node, depth)),
                Some(_) => {}
                None => by |= part.kind() == K::BY_KW,
            }
        }
        out
    }

    /// The aggregates of a `STATS`, each with its condition. Where each has one and there is no
    /// `BY`, Elasticsearch makes a `WHERE` of the query of what all of them ask
    /// (`ExtractAggregateCommonFilter.java`), and there it drops a null of an `OR`. Measured on
    /// 9.5.6.
    // unproved(library): it walks a `rowan` node
    fn aggregates(&self, command: &SyntaxNode, is_whole: bool, depth: usize) -> Vec<Field> {
        let is_by = |part: &SyntaxElement| part.kind() == K::BY_KW;
        let nodes = command.children_with_tokens().take_while(|n| !is_by(n));
        let was_inside = self.is_inside.replace(true);
        let (mut gives, only): (Vec<Field>, Vec<Option<SyntaxNode>>) = nodes
            .filter_map(|part| Some(self.field_of(part.as_node()?, depth)))
            .unzip();
        self.is_inside.set(was_inside);
        let live: Vec<bool> = (0..gives.len()).map(|n| is_live(&gives, n)).collect();
        let own = self.with_own_conditions(&gives, &only, &live);
        let asked = if is_whole && !own.contains(&true) {
            self.asked_by_all(&only, &live)
        } else {
            Vec::new()
        };
        let parts: Vec<Vec<SyntaxNode>> = only
            .iter()
            .map(|of| of.as_ref().map_or_else(Vec::new, conditions))
            .collect();
        // One that asks for more leaves the others a condition of their own too.
        let is_filter = !asked.is_empty()
            && parts.iter().zip(&live).all(|(parts, live)| {
                !live || parts.iter().all(|of| asked.contains(&self.said(of)))
            });
        for (n, ((field, only), parts)) in gives.iter_mut().zip(only).zip(parts).enumerate() {
            field.is_filter = is_filter;
            let Some(only) = only else { continue };
            let live = live.get(n) == Some(&true);
            let was_inside = self.is_inside.replace(own.get(n) == Some(&true));
            field.only = Some(if is_filter && live {
                self.condition(&only, depth)
            } else if asked.is_empty() || !live {
                self.expr(&only, depth)
            } else {
                self.partly(&only, &parts, &asked, depth)
            });
            self.is_inside.set(was_inside);
        }
        gives
    }

    /// What a node says, but for its spaces and the case of its keywords.
    fn said(&self, node: &SyntaxNode) -> &[Word<'_>] {
        self.words(at(node))
    }

    /// Which live fields of a `STATS` compute something of their aggregates, as `COUNT(*) + 1`,
    /// but for those whose aggregates the engine takes from fields before them.
    // unproved(library): it walks `rowan` nodes
    fn with_own_conditions(
        &self,
        gives: &[Field],
        only: &[Option<SyntaxNode>],
        live: &[bool],
    ) -> Vec<bool> {
        let mut before: Vec<(&[Word<'_>], &[Word<'_>])> = Vec::new();
        let fields = gives.iter().zip(only).zip(live);
        fields
            .map(|((field, only), live)| {
                let asks = only.as_ref().map_or(&[][..], |only| self.said(only));
                if *live && is_aggregate(&field.value) {
                    before.push((self.words(field.value.at), asks));
                    return false;
                }
                *live && !self.is_taken(&field.value, asks, &before)
            })
            .collect()
    }

    /// The conditions that every live aggregate of a `STATS` has.
    // unproved(library): it walks `rowan` nodes
    fn asked_by_all(&self, only: &[Option<SyntaxNode>], live: &[bool]) -> Vec<&[Word<'_>]> {
        let mut all: Option<Vec<&[Word<'_>]>> = None;
        for (only, _) in only.iter().zip(live).filter(|(_, live)| **live) {
            let Some(only) = only else {
                return Vec::new();
            };
            let parts = conditions(only);
            let mine: Vec<&[Word<'_>]> = parts.iter().map(|of| self.said(of)).collect();
            match &mut all {
                Some(all) => all.retain(|of| mine.contains(of)),
                None => all = Some(mine),
            }
        }
        all.unwrap_or_default()
    }

    /// Whether every aggregate in an expression is one of these, each with its condition.
    // unproved(library): it compares tokens of the query
    fn is_taken(
        &self,
        of: &Expr,
        asks: &[Word<'_>],
        before: &[(&[Word<'_>], &[Word<'_>])],
    ) -> bool {
        let is_taken = |of: &Expr| self.is_taken(of, asks, before);
        match &of.says {
            Says::Call(_) if is_aggregate(of) => before.contains(&(self.words(of.at), asks)),
            Says::Call(call) => call.args.iter().all(is_taken),
            Says::Minus(of) | Says::Cast(of, _) => is_taken(of),
            Says::Chain(first, rest) => is_taken(first) && rest.iter().all(|(_, of)| is_taken(of)),
            Says::Number(_) | Says::Text(_) | Says::Bool(_) => true,
            _ => false,
        }
    }

    /// The condition of an aggregate of which the others ask only some parts.
    // unproved(library): it walks `rowan` nodes
    fn partly(
        &self,
        only: &SyntaxNode,
        parts: &[SyntaxNode],
        asked: &[&[Word<'_>]],
        depth: usize,
    ) -> Expr {
        let place = at(only);
        let text = self.unsaid.borrow().get(&(place.start, place.end)).copied();
        if let Some(text) = text {
            return self.unsaid(only, text, depth);
        }
        // The engine makes two conditions of it, and one of them again.
        if self.has_no_rule(&[only], 2) {
            return self.unsaid(only, at(&bare(only)), depth);
        }
        let mut read = parts.iter().map(|of| {
            if asked.contains(&self.said(of)) {
                self.shared(of, depth + 1)
            } else {
                self.expr(of, depth + 1)
            }
        });
        let outer = at(only);
        let at = at(&bare(only));
        let says = match (read.next(), parts.len()) {
            (Some(one), 1) => return Expr { outer, ..one },
            (first, _) => Says::All(self.with_plain_tests(first.into_iter().chain(read).collect())),
        };
        Expr {
            at,
            outer,
            has_parameter: holds(&self.parameters, at),
            has_name: holds(&self.columns, at),
            says,
        }
    }

    /// A field of `ROW`, `EVAL`, `STATS` or `BY`: its name, value and condition.
    // unproved(library): it walks a `rowan` node
    fn field(&self, field: &SyntaxNode, depth: usize) -> Field {
        let (of, only) = self.field_of(field, depth);
        Field {
            only: only.map(|n| self.expr(&n, depth)),
            ..of
        }
    }

    /// A field without its condition, and where that is.
    // unproved(library): it walks a `rowan` node
    fn field_of(&self, field: &SyntaxNode, depth: usize) -> (Field, Option<SyntaxNode>) {
        let (mut name, mut value, mut only) = (None, None, None);
        let mut after = K::EQ;
        let assigned = has(field, K::EQ);
        if matches!(
            field.kind(),
            K::AGGREGATE_FIELD | K::FIELD_ASSIGNMENT_OR_EXPRESSION
        ) {
            for part in field.children_with_tokens() {
                let Some(part) = part.as_node() else {
                    if part.kind() == K::WHERE_KW {
                        after = K::WHERE_KW;
                    }
                    continue;
                };
                if after == K::WHERE_KW {
                    only.get_or_insert_with(|| part.clone());
                } else if assigned && name.is_none() {
                    name = Some(part.clone());
                } else {
                    value.get_or_insert_with(|| part.clone());
                }
            }
        } else {
            value = Some(field.clone());
        }
        let name = match (&name, &value) {
            (_, None) => Title::Parameter,
            (Some(node), _) => self.name(node).map_or(Title::Parameter, Title::Name),
            // A column keeps its name, and anything else has the text of the
            // whole field, its condition too.
            (None, Some(node)) => self
                .name(node)
                .filter(|_| node.kind() == K::QUALIFIED_NAME && only.is_none())
                .map_or(Title::Text, Title::Name),
        };
        let of = Field {
            at: at(field),
            name,
            value: value.map_or_else(|| broken(at(field)), |n| self.expr(&n, depth)),
            only: None,
            is_filter: false,
        };
        (of, only)
    }

    // unproved(library): it walks a `rowan` node
    fn patterns(&self, command: &SyntaxNode) -> Vec<Pattern> {
        command
            .children()
            .map(|node| Pattern {
                at: at(&node),
                name: self.name(&node),
                pieces: self.between_stars(&node),
            })
            .collect()
    }

    /// The texts between the stars of a name pattern: a `*` in backquotes is a character.
    // unproved(library): it walks a `rowan` node
    fn between_stars(&self, pattern: &SyntaxNode) -> Vec<String> {
        let mut pieces = Vec::new();
        let mut piece = String::new();
        let tokens = pattern
            .descendants_with_tokens()
            .filter_map(|of| of.into_token());
        for token in tokens {
            let text = token.text();
            match token.kind() {
                K::WHITESPACE | K::COMMENT => {}
                K::QUOTED_IDENT => {
                    let inner = text.get(1..text.len().saturating_sub(1));
                    piece.push_str(&inner.unwrap_or_default().replace("``", "`"));
                }
                _ => {
                    let mut parts = text.split('*');
                    piece.push_str(parts.next().unwrap_or_default());
                    for part in parts {
                        pieces.push(std::mem::replace(&mut piece, part.to_owned()));
                    }
                }
            }
        }
        pieces.push(piece);
        pieces
    }

    // unproved(library): it walks a `rowan` node
    fn renames(&self, command: &SyntaxNode) -> Vec<Rename> {
        command
            .children()
            .map(|clause| {
                let names: Option<Vec<String>> = clause.children().map(|n| self.name(&n)).collect();
                let names = match names.as_deref() {
                    Some([one, other]) if has(&clause, K::AS_KW) => {
                        Some((one.clone(), other.clone()))
                    }
                    Some([one, other]) => Some((other.clone(), one.clone())),
                    _ => None,
                };
                Rename {
                    at: at(&clause),
                    names,
                }
            })
            .collect()
    }

    // unproved(library): it walks a `rowan` node
    fn keys(&self, command: &SyntaxNode, depth: usize) -> Vec<Key> {
        let mut keys = Vec::new();
        for key in command.children() {
            let (mut is_descending, mut nulls_first) = (false, None);
            let mut by = key.clone();
            if key.kind() == K::ORDER_EXPRESSION {
                for part in key.children_with_tokens() {
                    match part.kind() {
                        K::DESC_KW => is_descending = true,
                        K::FIRST_KW => nulls_first = Some(true),
                        K::LAST_KW => nulls_first = Some(false),
                        _ => {}
                    }
                }
                let Some(inner) = key.children().next() else {
                    continue;
                };
                by = inner;
            }
            keys.push(Key {
                by: self.expr(&by, depth),
                is_descending,
                nulls_first,
            });
        }
        keys
    }

    // unproved(library): it walks a `rowan` node
    fn grok(&self, command: &SyntaxNode, depth: usize) -> Does {
        let mut parts = command.children();
        let of = parts.next();
        let patterns: Vec<SyntaxNode> = parts.take_while(|n| n.kind() == K::STRING).collect();
        let (Some(of), [pattern]) = (of, patterns.as_slice()) else {
            return self.other(command, depth);
        };
        let Some(text) = crate::check::string_value(self.text(pattern)) else {
            return self.other(command, depth);
        };
        Does::Grok(Grok {
            of: self.expr(&of, depth),
            is_value: is_value(command, &of),
            pattern: self.expr(pattern, depth),
            sets: crate::columns::grok_names(&text),
        })
    }

    // unproved(library): it walks a `rowan` node
    fn join(&self, command: &SyntaxNode, depth: usize) -> Join {
        let parts: Vec<SyntaxNode> = command.children().collect();
        let on: Option<Vec<String>> = parts
            .iter()
            .skip(1)
            .filter(|n| n.kind() != K::JOIN_QUALIFIER)
            .map(|n| self.name(n).filter(|_| n.kind() == K::QUALIFIED_NAME))
            .collect();
        let lookup = match (on, parts.first()) {
            (Some(on), Some(index)) if has(command, K::LOOKUP_KW) => Some(Lookup {
                index: inside_quotes(at(index), self.text(index)),
                on,
            }),
            _ => None,
        };
        Join {
            name: called(command),
            parts: self.given(command, depth),
            lookup,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn given(&self, command: &SyntaxNode, depth: usize) -> Vec<Given> {
        command
            .children()
            .filter(|n| !matches!(n.kind(), K::NAMED_PARAMETERS | K::MAP_EXPRESSION))
            .map(|part| {
                if is_value(command, &part) {
                    Given::Value(self.expr(&part, depth))
                } else {
                    Given::Text(at(&part))
                }
            })
            .collect()
    }

    // unproved(library): it walks a `rowan` node
    fn other(&self, command: &SyntaxNode, depth: usize) -> Does {
        let kind = match command.kind() {
            K::CHANGE_POINT_COMMAND => Command::ChangePoint,
            K::COMPLETION_COMMAND => Command::Completion,
            K::DISSECT_COMMAND => Command::Dissect,
            K::ENRICH_COMMAND => Command::Enrich,
            K::GROK_COMMAND => Command::Grok,
            K::IP_LOCATION_COMMAND => Command::IpLocation,
            K::REGISTERED_DOMAIN_COMMAND => Command::RegisteredDomain,
            K::SAMPLE_COMMAND => Command::Sample,
            K::URI_PARTS_COMMAND => Command::UriParts,
            K::USER_AGENT_COMMAND => Command::UserAgent,
            _ => Command::Else,
        };
        let sets = self.sets(command);
        Does::Other(Other {
            name: called(command),
            kind,
            parts: self.given(command, depth),
            target: command.children().next().and_then(|n| self.name(&n)),
            is_assigned: has(command, K::EQ),
            has_as: has(command, K::AS_KW),
            has_options: command.children().any(|n| n.kind() == K::NAMED_PARAMETERS),
            sets,
        })
    }

    /// The columns that a `DISSECT` or an `ENRICH` sets, where the query says which.
    // unproved(library): it walks a `rowan` node
    fn sets(&self, command: &SyntaxNode) -> Option<Vec<String>> {
        match command.kind() {
            K::DISSECT_COMMAND => {
                let patterns: Vec<SyntaxNode> = command
                    .children()
                    .skip(1)
                    .take_while(|n| n.kind() == K::STRING)
                    .collect();
                match patterns.as_slice() {
                    [pattern] => crate::check::string_value(self.text(pattern))
                        .and_then(|of| crate::columns::dissect_keys(&of)),
                    _ => None,
                }
            }
            K::ENRICH_COMMAND => {
                let with: Vec<SyntaxNode> = command
                    .children()
                    .filter(|n| n.kind() == K::ENRICH_WITH_CLAUSE)
                    .collect();
                if with.is_empty() {
                    None
                } else {
                    with.iter()
                        .map(|clause| self.name(&clause.children().next()?))
                        .collect()
                }
            }
            _ => None,
        }
    }

    /// Reads the `WHERE`s of a pipeline that the engine makes one `AND` of
    /// (`PushDownAndCombineFilters.java`), where one asks for the null of a column that another
    /// reads: no row passes `WHERE m IS NULL | WHERE NOT (m == 1 AND n == 2)`. A `WHERE` side
    /// that reads a column computed between them stays where it is. Measured on 9.5.6.
    // unproved(library): it walks `rowan` nodes
    fn put_together(&self, pipeline: &SyntaxNode, depth: usize) {
        let (mut run, mut computed) = (Vec::new(), Vec::new());
        // Whether only `WHERE` and `SORT` are in the run, so that all of its columns are still
        // there, and the keys of the `INLINE STATS` before it.
        let (mut is_plain, mut keys) = (true, Vec::new());
        self.ask_over_branches(pipeline);
        for command in pipeline.children() {
            let is_over = match command.kind() {
                K::WHERE_COMMAND => {
                    let condition = command.children().next();
                    let one = condition.and_then(|of| self.beside_others(of, &computed, &keys));
                    run.extend(one.filter(|_| run.len() < MOST_SIDES));
                    false
                }
                K::SORT_COMMAND => false,
                K::STATS_COMMAND => {
                    self.ask_with_stats(&run, &command);
                    true
                }
                K::INLINE_STATS_COMMAND => {
                    let Some(sets) = self.stats_sets(&command) else {
                        continue;
                    };
                    let is_keyed = has(&command, K::BY_KW);
                    let is_read = run
                        .iter()
                        .flat_map(|one: &Together| &one.names)
                        .any(|(at, _)| sets.iter().any(|name| self.is_called(*at, name)));
                    let is_first = run.iter().all(|one| !one.is_counted);
                    if is_plain && is_first && !is_keyed && !is_read {
                        self.read_together(&run, depth);
                        for one in &mut run {
                            one.is_counted = true;
                        }
                        computed.extend(sets);
                        false
                    } else {
                        true
                    }
                }
                _ => {
                    if command.kind() == K::RENAME_COMMAND {
                        for (from, to) in
                            self.renames(&command).into_iter().filter_map(|of| of.names)
                        {
                            keys.iter_mut()
                                .filter(|key| **key == from)
                                .for_each(|key| key.clone_from(&to));
                        }
                    }
                    // What is moved over an `INLINE STATS` reads the columns as they are there.
                    is_plain &= run.is_empty();
                    run.last().is_some_and(|one| one.is_counted)
                        || self.leaves_rows(&command, &mut computed).is_none()
                }
            };
            // What is computed before the first of them is there for each.
            if run.is_empty() {
                computed.clear();
            }
            if is_over {
                self.read_together(&run, depth);
                (run, computed) = (Vec::new(), Vec::new());
                is_plain = true;
                keys = self.stats_keys(&command);
            }
        }
        self.read_together(&run, depth);
    }

    /// A condition as one of a run. None for one that the engine puts before the run, since it
    /// reads only the keys of the `INLINE STATS` there, and for one with a subquery.
    // unproved(library): it walks a `rowan` node
    fn beside_others(
        &self,
        condition: SyntaxNode,
        computed: &[String],
        keys: &[String],
    ) -> Option<Together> {
        if condition
            .descendants()
            .any(|of| of.kind() == K::FROM_COMMAND)
        {
            return None;
        }
        let all = own_names(&condition);
        let is_in = |of: &SyntaxNode, names: &[String]| {
            self.name(of).is_none_or(|name| names.contains(&name))
        };
        if !keys.is_empty() && all.iter().all(|of| is_in(of, keys)) {
            return None;
        }
        let (stay, go): (Vec<_>, Vec<_>) = all.iter().partition(|of| is_in(of, computed));
        let is_test = |of: &SyntaxNode| {
            let mut around = of.ancestors().skip(1);
            let of = around.find(|of| of.kind() != K::PARENTHESIZED_EXPRESSION);
            of.is_some_and(|of| of.kind() == K::IS_NULL_EXPRESSION)
        };
        Some(Together {
            names: go.iter().map(|of| (at(of), is_test(of))).collect(),
            computed: stay.iter().map(|of| at(of)).collect(),
            condition,
            is_counted: false,
        })
    }

    /// Whether the name of a column at a place is this one.
    // unproved(library): it compares texts
    fn is_called(&self, at: ByteSpan, name: &str) -> bool {
        let words = self.words(at).iter().map(|(_, text)| *text);
        words.collect::<String>() == name
    }

    /// The columns that an `INLINE STATS` sets. None where nothing after it reads one of them:
    /// the engine takes such a command away.
    // unproved(library): it walks `rowan` nodes
    fn stats_sets(&self, stats: &SyntaxNode) -> Option<Vec<String>> {
        let mut sets = Vec::new();
        let mut is_by = false;
        for part in stats.children_with_tokens() {
            is_by |= part.kind() == K::BY_KW;
            let Some(field) = part.as_node() else {
                continue;
            };
            if has(field, K::EQ) {
                let name = field.children().next();
                sets.push(name.and_then(|of| self.name(&of)).unwrap_or_default());
            } else if !is_by || {
                // `BY k` leaves the column as it is.
                let inner = field.children().next().map(|of| of.kind());
                ![Some(field.kind()), inner].contains(&Some(K::QUALIFIED_NAME))
            } {
                sets.push(self.text(field).to_owned());
            }
        }
        let mut live: Vec<String> = sets.clone();
        let after = std::iter::successors(stats.next_sibling(), SyntaxNode::next_sibling);
        for command in after.take(MOST_SIDES) {
            if command.kind() == K::DROP_COMMAND {
                let drops = self.patterns(&command);
                live.retain(|name| !drops.iter().any(|of| is_of(of, name)));
                if live.is_empty() {
                    return None;
                }
                continue;
            }
            let is_read = |of: &SyntaxNode| match of.kind() {
                K::NAME_PATTERN => {
                    let pattern = Pattern {
                        at: at(of),
                        name: self.name(of),
                        pieces: self.between_stars(of),
                    };
                    live.iter().any(|name| is_of(&pattern, name))
                }
                K::QUALIFIED_NAME => self.name(of).is_none_or(|name| live.contains(&name)),
                _ => false,
            };
            if command.descendants().any(|of| is_read(&of)) {
                break;
            }
            if matches!(command.kind(), K::KEEP_COMMAND | K::STATS_COMMAND) {
                return None;
            }
        }
        Some(sets)
    }

    /// What the columns that an `INLINE STATS` groups by are called after it.
    // unproved(library): it walks a `rowan` node
    fn stats_keys(&self, stats: &SyntaxNode) -> Vec<String> {
        if stats.kind() != K::INLINE_STATS_COMMAND {
            return Vec::new();
        }
        let parts = stats.children_with_tokens();
        let keys = parts.skip_while(|part| part.kind() != K::BY_KW);
        let keys = keys.filter_map(|part| part.into_node());
        // `BY w = m` names one.
        let names = keys.filter_map(|of| {
            let first = of.children().next();
            let first = first.filter(|first| has(&of, K::EQ) || at(first) == at(&of));
            self.name(&first.unwrap_or(of))
        });
        names.collect()
    }

    /// Adds the columns that a command between two `WHERE`s sets or names anew. None for one that
    /// the engine puts no `WHERE` before.
    // unproved(library): it walks a `rowan` node
    fn leaves_rows(&self, command: &SyntaxNode, computed: &mut Vec<String>) -> Option<()> {
        match command.kind() {
            K::RENAME_COMMAND
            | K::MV_EXPAND_COMMAND
            | K::DISSECT_COMMAND
            | K::GROK_COMMAND
            | K::ENRICH_COMMAND => self.compute(command, computed, &mut MOST_SIDES.clone()),
            K::SORT_COMMAND | K::KEEP_COMMAND | K::DROP_COMMAND => Some(()),
            K::EVAL_COMMAND => {
                for field in command.children().filter(|of| has(of, K::EQ)) {
                    computed.extend(field.children().next().and_then(|of| self.name(&of)));
                }
                Some(())
            }
            _ => None,
        }
    }

    /// Whether a condition asks for the null of a column that another one reads, and none is
    /// asked for its null three times: what the engine makes of that has no rule (#6268).
    // unproved(library): it compares tokens of the query
    fn ask_null_of_another(&self, run: &[Together]) -> bool {
        let numbered = run.iter().enumerate();
        let names = numbered.flat_map(|(n, one)| one.names.iter().map(move |of| (n, of)));
        // Of each column: the condition that reads it first, whether another does, and how many
        // tests for a null it has.
        let mut read: BTreeMap<Vec<&str>, (usize, bool, usize)> = BTreeMap::new();
        for (n, (at, is_test)) in names {
            let words = self.words(*at).iter().map(|(_, text)| *text).collect();
            let of = read.entry(words).or_insert((n, false, 0));
            of.1 |= of.0 != n;
            of.2 += usize::from(*is_test);
        }
        // Where a side stays, the engine puts the others together in another order, and may keep one
        // of two tests.
        let is_parted = run.iter().any(|one| !one.computed.is_empty());
        let most = if is_parted { 2 } else { 3 };
        // A column computed in between that is called as one before it is another.
        let mut computed = run.iter().flat_map(|one| &one.computed);
        let is_other = computed.any(|at| {
            let words: Vec<&str> = self.words(*at).iter().map(|(_, text)| *text).collect();
            read.contains_key(&words)
        });
        !is_other
            && read
                .values()
                .any(|(_, is_shared, tests)| *is_shared && *tests > 0)
            && read.values().all(|(_, _, tests)| *tests < most)
    }

    /// Reads conditions that all have to hold as one, and keeps what is left of each.
    // unproved(library): it walks `rowan` nodes
    fn read_together(&self, run: &[Together], depth: usize) {
        if run.len() < 2 || depth > DEEPEST || run.last().is_none_or(|one| one.is_counted) {
            return;
        }
        let is_asked = |one: &Together| {
            let here = at(&one.condition);
            self.unsaid.borrow().contains_key(&(here.start, here.end))
        };
        if run.iter().any(is_asked) {
            return;
        }
        let conditions: Vec<&SyntaxNode> = run.iter().map(|one| &one.condition).collect();
        // Over an `INLINE STATS` the engine writes those before it twice.
        let most = if run.iter().any(|one| one.is_counted) {
            2
        } else {
            MANY
        };
        if self.has_no_rule(&conditions, most) || self.tells_null(&conditions, true) {
            self.ask(
                &run.iter()
                    .map(|one| (&one.condition, one.is_counted))
                    .collect::<Vec<_>>(),
            );
            return;
        }
        let all: Vec<(Vec<SyntaxNode>, Vec<ByteSpan>)> = run
            .iter()
            .map(|one| every_side(&bare(&one.condition)))
            .collect();
        let sides: Vec<&SyntaxNode> = all.iter().flat_map(|(sides, _)| sides).collect();
        if sides.len() > MOST_SIDES || !self.ask_null_of_another(run) {
            return;
        }
        let was_where = self.is_where.replace(true);
        let mut told = Parts {
            reader: self,
            sides: Vec::new(),
            things: RefCell::new(Vec::new()),
            read: Vec::new(),
            asks_null: run
                .iter()
                .flat_map(|one| asks_null(&one.condition, ByteSpan::new(0, self.source.len())))
                .collect(),
        };
        let (mut written, mut stay): (Vec<Sides>, Vec<Vec<Sides>>) = (Vec::new(), Vec::new());
        for one in run {
            // The engine simplifies each by itself before it makes one of them.
            let of = self.sides(&one.condition, &mut told, depth);
            let (go, here) = parted(&of.simplified(&mut told, true), run, &told.sides);
            let two = |left, right| Sides::Two(true, Box::new(left), Box::new(right));
            written.extend(go.into_iter().reduce(two));
            stay.push(here);
        }
        // The last two are one first: `a AND (b AND c)`.
        let written = written
            .into_iter()
            .rev()
            .reduce(|right, left| Sides::Two(true, Box::new(left), Box::new(right)))
            .unwrap_or(Sides::Constant(true));
        self.is_where.set(was_where);
        let of = written.simplified(&mut told, true);
        let (mut before, mut after) = (Vec::new(), Vec::new());
        written.numbers(&mut before);
        of.numbers(&mut after);
        before.sort_unstable();
        after.sort_unstable();
        if before == after {
            let read = told.read.into_iter();
            let read = read.map(|of| ((of.at.start, of.at.end), of));
            self.seen.borrow_mut().extend(read);
            return;
        }
        let Some(mut left) = self.left_of(&of, &told.sides, run) else {
            return;
        };
        for (left, stay) in left.iter_mut().zip(&stay) {
            let stay = stay.iter().inspect(|side| side.numbers(&mut after));
            left.extend(stay.map(|side| self.side(side, &told.sides, written_at(run))));
        }
        self.simplified
            .borrow_mut()
            .extend(all.iter().flat_map(|(_, around)| around));
        // The `AND` of a condition of which some sides stay: every one of them may be alone now.
        let parted = run.iter().filter(|one| !one.computed.is_empty());
        self.simplified
            .borrow_mut()
            .extend(parted.map(|one| at(&bare(&one.condition))));
        let stay = after.into_iter().filter_map(|n| told.sides.get(n));
        let stay: Vec<ByteSpan> = stay
            .filter(|part| part.from.is_none())
            .map(|part| part.of.at)
            .collect();
        let gone = sides
            .into_iter()
            .map(at)
            .filter(|side| !stay.contains(side));
        self.dropped.borrow_mut().extend(gone);
        self.keep(run, left);
    }

    /// The parts of an `AND` of conditions that are of each. None where one is of two.
    // unproved(library): it builds the reader's expressions
    fn left_of(&self, of: &Sides, told: &[Part], run: &[Together]) -> Option<Vec<Vec<Expr>>> {
        let mut left: Vec<Vec<Expr>> = run.iter().map(|_| Vec::new()).collect();
        let mut stack = vec![of];
        while let Some(side) = stack.pop() {
            match side {
                Sides::Two(true, one, other) | Sides::Taken(_, _, true, one, other) => {
                    stack.extend([&**other, &**one]);
                }
                Sides::Constant(true) => {}
                Sides::Constant(false) => left
                    .iter_mut()
                    .for_each(|of| of.push(made(written_at(run), Says::Bool(false)))),
                _ => {
                    let part = self.side(side, told, written_at(run));
                    let within = |of: &Together| {
                        let of = at(&of.condition);
                        of.start <= part.at.start && part.at.end <= of.end
                    };
                    let place = run.iter().position(within);
                    left.get_mut(place?)?.push(part);
                }
            }
        }
        Some(left)
    }

    /// Keeps what is left of each of some conditions.
    // unproved(library): it reads `rowan` nodes
    fn keep(&self, run: &[Together], left: Vec<Vec<Expr>>) {
        let mut counted = Vec::new();
        for (one, mut parts) in run.iter().zip(left) {
            if one.is_counted {
                counted.extend(parts);
                continue;
            }
            parts.splice(0..0, std::mem::take(&mut counted));
            let here = at(&bare(&one.condition));
            let of = match parts.len() {
                0 => made(here, Says::Bool(true)),
                1 => parts.remove(0),
                _ => Expr {
                    at: here,
                    outer: here,
                    has_parameter: holds(&self.parameters, here),
                    has_name: holds(&self.columns, here),
                    says: Says::All(self.with_plain_tests(parts)),
                },
            };
            let here = at(&one.condition);
            let mut together = self.together.borrow_mut();
            together.insert((here.start, here.end), of);
        }
    }

    /// The condition of a `WHERE`.
    // unproved(library): it walks a `rowan` node
    fn condition(&self, node: &SyntaxNode, depth: usize) -> Expr {
        let was_where = self.is_where.replace(true);
        let place = at(node);
        let asked = self.unsaid.borrow().get(&(place.start, place.end)).copied();
        let asked = asked.map(|of| self.unsaid(node, of, depth));
        let of = asked.or_else(|| self.together.borrow_mut().remove(&(place.start, place.end)));
        let of = of.or_else(|| self.beside_a_list(&bare(node), depth, true));
        let mut of = match of {
            Some(of) => Expr {
                outer: at(node),
                ..of
            },
            None => self.expr(node, depth),
        };
        self.is_where.set(was_where);
        let constants = self.constants_before(node);
        if node.descendants().any(|of| lists_null(&of))
            && let Some(computed) = self.computed_before(node)
        {
            match &mut of.says {
                Says::All(parts) => parts
                    .iter_mut()
                    .for_each(|of| asked_of_index(of, &computed, &constants)),
                _ => asked_of_index(&mut of, &computed, &constants),
            }
        }
        self.with_constants(of, &constants, node, depth)
    }

    /// Whether a name is of a column of which something is known.
    fn is_any(&self, name: &SyntaxNode, constants: &Constants) -> bool {
        let name = self.name(name);
        name.is_some_and(|name| constants.get(&name).is_some())
    }

    /// Whether what a null makes of a condition takes more rules than are written here.
    // unproved(library): it walks a `rowan` node
    fn has_more_rules(&self, node: &SyntaxNode, constants: &Constants) -> bool {
        let lists_null = node.descendants().any(|of| lists_null(&of));
        let is = |of: &SyntaxNode| {
            let name = self.name(of)?;
            constants.get(&name).map(|of| &of.is)
        };
        let is_null = |of: &SyntaxNode| is(of).is_some_and(|of| *of != Is::There);
        let names = own_names(node);
        let can_be_null = names.iter().any(is_null);
        // `m == c AND m == 2` under a `NOT` is false for all rows with another `c`.
        let is_compared = |of: &SyntaxNode| {
            let sides = chain(of, K::AND_EXPRESSION);
            let mut read: BTreeMap<Option<String>, (usize, bool)> = BTreeMap::new();
            for side in &sides {
                let names = own_names(side);
                let (told, other): (Vec<_>, Vec<_>) =
                    names.iter().partition(|of| self.is_any(of, constants));
                let other: BTreeSet<Option<String>> =
                    other.iter().map(|of| self.name(of)).collect();
                for name in other {
                    let (times, is_beside) = read.entry(name).or_default();
                    *times += 1;
                    *is_beside |= !told.is_empty();
                }
            }
            read.values()
                .any(|(times, is_beside)| *times > 1 && *is_beside)
        };
        let is_under = |of: &SyntaxNode| {
            let around = of.ancestors().skip(1);
            let mut around = around
                .take_while(|of| at(of).start >= at(node).start && at(of).end <= at(node).end);
            around.any(|of| matches!(of.kind(), K::NOT_EXPRESSION | K::COMPARISON))
        };
        let mut all = node
            .descendants()
            .filter(|of| of.kind() == K::AND_EXPRESSION);
        if all.any(|of| is_under(&of) && is_compared(&of)) {
            return true;
        }
        if !can_be_null && !lists_null {
            return self.tests_twice(node, |of| is(of).is_some());
        }
        let is_open = |of: &SyntaxNode| matches!(is(of), Some(Is::Open));
        let tells = |of: &SyntaxNode| own_names(of).iter().any(|of| self.is_any(of, constants));
        let is_twice = |of: &SyntaxNode| {
            let mut read = BTreeSet::new();
            let sides = chain(of, K::AND_EXPRESSION);
            sides.iter().any(|side| {
                let names = own_names(side);
                let names = names.iter().filter(|of| self.is_any(of, constants));
                let names: BTreeSet<Option<String>> = names.map(|of| self.name(of)).collect();
                names.into_iter().any(|name| !read.insert(name))
            })
        };
        let is_more = |of: SyntaxNode| match of.kind() {
            // A condition that a function is given.
            K::FUNCTION_CALL => of.descendants().any(|of| is_logic(&of)) && tells(&of),
            // Nor is it written here what an `n IN (1, null)` beside a constant does
            // in an `AND` under a `NOT`.
            K::AND_EXPRESSION => is_under(&of) && (is_twice(&of) || lists_null && tells(&of)),
            K::IN_EXPRESSION => own_names(&of)
                .iter()
                .skip_while(|name| {
                    of.children()
                        .next()
                        .is_some_and(|of| at(name).end <= at(&of).end)
                })
                .any(|of| self.is_any(of, constants)),
            _ => false,
        };
        names.iter().any(is_open)
            || lists_null && can_be_null
            || self.tests_twice(node, |_| true)
            || node.descendants().any(is_more)
    }

    /// Whether a condition has an `m IS NULL` and reads `m` elsewhere too, for some columns.
    // unproved(library): it walks a `rowan` node
    fn tests_twice(&self, node: &SyntaxNode, is_it: impl Fn(&SyntaxNode) -> bool) -> bool {
        let names = own_names(node);
        let around = |of: &SyntaxNode| of.parent().filter(|of| of.kind() == K::IS_NULL_EXPRESSION);
        let is_denied = |of: &SyntaxNode| {
            let mut around = of.ancestors().skip(1);
            let of = around.find(|of| of.kind() != K::PARENTHESIZED_EXPRESSION);
            of.is_some_and(|of| of.kind() == K::NOT_EXPRESSION)
        };
        names.iter().filter(|name| is_it(name)).any(|name| {
            around(name).is_some_and(|test| has(&test, K::NOT_KW) == is_denied(&test))
                && names
                    .iter()
                    .filter(|of| self.said(of) == self.said(name))
                    .count()
                    > 1
        })
    }

    /// A condition as the engine reads it with the columns that have one value for all rows.
    fn with_constants(
        &self,
        of: Expr,
        constants: &Constants,
        node: &SyntaxNode,
        depth: usize,
    ) -> Expr {
        if constants.is_empty() {
            return of;
        }
        if !own_names(node).iter().any(|of| self.is_any(of, constants)) {
            return of;
        }
        let told = if self.has_more_rules(node, constants) {
            None
        } else {
            constants.told(of)
        };
        let Some((of, changed)) = told else {
            return self.unsaid(node, at(node), depth);
        };
        self.simplified.borrow_mut().extend(changed);
        of
    }

    /// The columns that have one value for all rows where a condition stands, if it has a `NOT`
    /// around an `AND` or an `OR`: without one a null and false are the same to a `WHERE`.
    // unproved(library): it walks `rowan` nodes
    fn constants_before(&self, node: &SyntaxNode) -> Constants {
        let is_denied = node.descendants().any(|of| match of.kind() {
            K::NOT_EXPRESSION => denied(&of).is_some_and(|of| is_logic(&of)),
            K::COMPARISON => of.children().any(|of| is_logic(&bare(&of))),
            _ => false,
        });
        let of = |command: &SyntaxNode| {
            matches!(
                command.kind(),
                K::WHERE_COMMAND | K::STATS_COMMAND | K::INLINE_STATS_COMMAND
            )
        };
        let command = node.ancestors().find(of).filter(|_| is_denied);
        let mut left = MOST_SIDES;
        let constants = command.and_then(|command| self.constants_at(&command, &mut left));
        constants.unwrap_or_default()
    }

    /// The same where a command stands, in at most `left` commands.
    // unproved(library): it walks `rowan` nodes
    fn constants_at(&self, command: &SyntaxNode, left: &mut usize) -> Option<Constants> {
        let mut constants = Constants::default();
        for command in commands_before(command, left)?.iter().rev() {
            self.tell(command, &mut constants, left)?;
        }
        Some(constants)
    }

    /// What a command makes of the columns that have one value for all rows.
    // unproved(library): it walks a `rowan` node
    fn tell(
        &self,
        command: &SyntaxNode,
        constants: &mut Constants,
        left: &mut usize,
    ) -> Option<()> {
        let of_each =
            |of: &mut dyn Iterator<Item = SyntaxNode>, first: &Constants, left: &mut usize| {
                let mut all: Option<Constants> = None;
                for pipeline in of {
                    let mut own = first.clone();
                    for command in pipeline.children() {
                        *left = left.checked_sub(1)?;
                        self.tell(&command, &mut own, left)?;
                    }
                    match &mut all {
                        Some(all) => all.meet(own),
                        None => all = Some(own),
                    }
                }
                Some(all.unwrap_or_default())
            };
        match command.kind() {
            K::FROM_COMMAND => {
                let is_query = |of: &SyntaxNode| of.kind() == K::SOURCE_SUBQUERY;
                let mut queries = command.children().filter(is_query);
                *constants = of_each(&mut queries, &Constants::default(), left)?;
                if command.children().nth(1).is_some() {
                    constants.open();
                }
            }
            K::FORK_COMMAND => {
                // The engine puts a condition into the branches, but not into each.
                *constants = of_each(&mut command.children(), constants, left)?;
                constants.open();
            }
            K::WHERE_COMMAND | K::SORT_COMMAND | K::SAMPLE_COMMAND => {}
            K::KEEP_COMMAND | K::DROP_COMMAND => {
                let is_keep = command.kind() == K::KEEP_COMMAND;
                let of = self.patterns(command);
                constants.lose(|name| of.iter().any(|of| is_of(of, name)) != is_keep);
            }
            K::LIMIT_COMMAND => constants.limit(),
            K::STATS_COMMAND => *constants = Constants::default(),
            K::EVAL_COMMAND | K::ROW_COMMAND => {
                for field in command.children().filter(|of| has(of, K::EQ)) {
                    let mut parts = field.children();
                    let name = self.name(&parts.next()?)?;
                    let of = self.told(&parts.next()?, constants);
                    constants.set(name, of);
                }
            }
            K::INLINE_STATS_COMMAND => {
                // A count is never null, by the name that it is given or its text.
                let is_count = |name: &String| {
                    command.children().any(|field| {
                        let mut parts = field.children().map(|of| bare(&of));
                        let first = parts.next().filter(|_| has(&field, K::EQ));
                        let of = if first.is_some() { parts.next() } else { None };
                        let is_called = first.and_then(|of| self.name(&of)).as_ref() == Some(name);
                        let words = of.iter().flat_map(|of| self.said(of)).map(|(_, text)| text);
                        let words: Vec<String> = words.take(2).map(|of| of.to_lowercase()).collect();
                        is_called && matches!(words.as_slice(), [of, open] if of == "count" && open == "(")
                            && of.is_some_and(|of| of.kind() == K::FUNCTION_CALL)
                    })
                };
                let is_keyed = has(command, K::BY_KW);
                for name in self.stats_sets(command).into_iter().flatten() {
                    let one = Constant {
                        is: if is_count(&name) { Is::There } else { Is::One },
                        is_run: true,
                    };
                    constants.set(name, (!is_keyed).then_some(one));
                }
            }
            K::RENAME_COMMAND => {
                for clause in self.renames(command) {
                    let (from, to) = clause.names?;
                    constants.rename(&from, to);
                }
            }
            K::MV_EXPAND_COMMAND => constants.set(self.name(&command.children().next()?)?, None),
            _ => {
                let mut sets = Vec::new();
                match self.compute(command, &mut sets, left) {
                    Some(()) => sets.into_iter().for_each(|name| constants.set(name, None)),
                    None => constants.open(),
                }
            }
        }
        Some(())
    }

    /// What is known of the value that an `EVAL` sets.
    // unproved(library): it walks a `rowan` node
    fn told(&self, value: &SyntaxNode, constants: &Constants) -> Option<Constant> {
        let value = bare(value);
        let (mut is_one, mut is_there, mut is_open, mut is_run) = (true, true, false, false);
        let (mut names, mut passes_null) = (Vec::new(), true);
        for of in value.descendants() {
            match of.kind() {
                K::QUALIFIED_NAME => {
                    let name = self.name(&of)?;
                    let Some(of) = constants.get(&name) else {
                        is_one = false;
                        continue;
                    };
                    is_run |= of.is_run;
                    match &of.is {
                        Is::There => is_there &= value.kind() == K::QUALIFIED_NAME,
                        Is::One => {
                            is_there = false;
                            names.push(name);
                        }
                        Is::Of(of) => {
                            is_one = false;
                            names.extend(of.iter().cloned());
                        }
                        Is::Open => is_open = true,
                    }
                }
                K::PARAMETER | K::FROM_COMMAND => is_open = true,
                // A sum or a product of small numbers, and a text of texts.
                K::NUMBER => is_there &= of == value || self.text(&of).len() < 5,
                K::STRING | K::BOOLEAN | K::PARENTHESIZED_EXPRESSION => {}
                K::BINARY_EXPRESSION | K::UNARY_EXPRESSION => {
                    is_there &= !has(&of, K::SLASH) && !has(&of, K::PERCENT);
                }
                K::FUNCTION_CALL => {
                    let name = self.said(&of).first().map(|(_, text)| text.to_lowercase());
                    let name = name.unwrap_or_default();
                    is_there &= name == "concat";
                    passes_null &= NULL_OF_NULL.contains(&name.as_str());
                }
                K::INLINE_CAST => is_there = false,
                K::IDENTIFIER | K::QUOTED_IDENTIFIER | K::TYPE_NAME => {}
                _ => (is_there, passes_null) = (false, false),
            }
        }
        let is = match (is_one, is_there) {
            _ if is_open => Is::Open,
            (true, true) => Is::There,
            (true, false) => Is::One,
            _ if names.is_empty() => return None,
            _ if passes_null => Is::Of(names),
            _ => Is::Open,
        };
        Some(Constant { is, is_run })
    }

    /// The columns that are computed before the command of a condition, where nothing before it
    /// keeps its tests from the index: the engine puts a `WHERE` before every command that
    /// leaves the rows as they are, and not before a `LIMIT`. None where the index is not asked.
    /// Measured on 9.5.6.
    // unproved(library): it walks `rowan` nodes
    fn computed_before(&self, node: &SyntaxNode) -> Option<Vec<String>> {
        let of =
            |command: &SyntaxNode| matches!(command.kind(), K::WHERE_COMMAND | K::STATS_COMMAND);
        let command = node.ancestors().find(of)?;
        // The reader asks this of every `WHERE`, so a query of thousands is not walked for each.
        self.computed_at(&command, &mut MOST_SIDES.clone())
    }

    /// The columns that are computed where a command stands, as `computed_before` has it, in at
    /// most `left` commands. A branch of a `FORK` goes on from the commands before the `FORK`.
    // unproved(library): it walks `rowan` nodes
    fn computed_at(&self, command: &SyntaxNode, left: &mut usize) -> Option<Vec<String>> {
        let before = commands_before(command, left)?;
        let mut computed = Vec::new();
        for command in before.iter().rev() {
            self.compute(command, &mut computed, left)?;
        }
        Some(computed)
    }

    /// Adds the columns that the commands of a subquery or of a branch compute.
    // unproved(library): it walks `rowan` nodes
    fn compute_all(
        &self,
        pipeline: &SyntaxNode,
        computed: &mut Vec<String>,
        left: &mut usize,
    ) -> Option<()> {
        for command in pipeline.children() {
            *left = left.checked_sub(1)?;
            self.compute(&command, computed, left)?;
        }
        Some(())
    }

    /// Adds the columns that a command computes, and takes away those that it reads from the
    /// index. None for a command that the engine puts no `WHERE` before.
    // unproved(library): it walks a `rowan` node
    fn compute(
        &self,
        command: &SyntaxNode,
        computed: &mut Vec<String>,
        left: &mut usize,
    ) -> Option<()> {
        match command.kind() {
            K::FROM_COMMAND => {
                // The index has no `_id` and `_version` to search.
                let metadata = command.descendants();
                let metadata = metadata.filter(|of| of.kind() == K::METADATA_FIELD);
                let metadata = metadata.map(|of| self.text(&of).to_owned());
                computed.extend(metadata.filter(|name| name != "_index" && name != "_ignored"));
                let mut all = Vec::new();
                for subquery in command.children() {
                    if subquery.kind() == K::SOURCE_SUBQUERY {
                        let mut own = Vec::new();
                        self.compute_all(&subquery, &mut own, left)?;
                        all.extend(own);
                    }
                }
                computed.extend(all);
            }
            K::WHERE_COMMAND
            | K::KEEP_COMMAND
            | K::DROP_COMMAND
            | K::SORT_COMMAND
            | K::SAMPLE_COMMAND => {}
            K::EVAL_COMMAND => {
                for field in command.children() {
                    self.compute_field(&field, computed)?;
                }
            }
            K::INLINE_STATS_COMMAND => {
                if let Some(sets) = self.stats_sets(command) {
                    if has(command, K::BY_KW) {
                        return None;
                    }
                    computed.extend(sets);
                }
            }
            K::RENAME_COMMAND => {
                for clause in self.renames(command) {
                    let (from, to) = clause.names?;
                    // The index has the words of a text whatever it is called.
                    let was_computed = computed.contains(&from) || is_text(&from);
                    computed.retain(|name| *name != from && *name != to);
                    if was_computed {
                        computed.push(to);
                    }
                }
            }
            K::MV_EXPAND_COMMAND => computed.push(self.name(&command.children().next()?)?),
            K::DISSECT_COMMAND | K::ENRICH_COMMAND => {
                computed.extend(self.sets(command)?);
            }
            K::GROK_COMMAND => {
                let pattern = command.children().skip(1).find(|n| n.kind() == K::STRING)?;
                let pattern = crate::check::string_value(self.text(&pattern))?;
                computed.extend(crate::columns::grok_names(&pattern)?);
            }
            K::FORK_COMMAND => {
                let mut all = vec!["_fork".to_owned()];
                for branch in command.children() {
                    let mut own = computed.clone();
                    self.compute_all(&branch, &mut own, left)?;
                    all.extend(own);
                }
                *computed = all;
            }
            _ => return None,
        }
        Some(())
    }

    /// Says of the column that a field sets whether it is computed: `z = n` is the column `n`.
    /// One without a name is called by its words.
    // unproved(library): it walks a `rowan` node
    fn compute_field(&self, field: &SyntaxNode, computed: &mut Vec<String>) -> Option<()> {
        if !has(field, K::EQ) {
            computed.push(self.text(field).to_owned());
            return Some(());
        }
        let mut parts = field.children();
        let name = self.name(&parts.next()?)?;
        let of = bare(&parts.next()?);
        let is_copy = of.kind() == K::QUALIFIED_NAME
            && self
                .name(&of)
                .is_some_and(|of| !computed.contains(&of) && !is_text(&of));
        computed.retain(|other| *other != name);
        if !is_copy {
            computed.push(name);
        }
        Some(())
    }

    /// An expression that is in `depth` expressions and pipelines.
    // unproved(library): it walks a `rowan` node
    fn expr(&self, node: &SyntaxNode, depth: usize) -> Expr {
        let outer = at(node);
        let node = bare(node);
        let at = at(&node);
        if let Some(of) = self.seen.borrow_mut().remove(&(at.start, at.end)) {
            return Expr { outer, ..of };
        }
        let anew = if self.is_inside.get() {
            self.inside(&node, depth)
        } else {
            self.beside_a_list(&node, depth, self.is_where.get())
        };
        if let Some(of) = anew {
            return Expr { outer, ..of };
        }
        let says = if depth > DEEPEST {
            Says::Deep
        } else {
            self.says(&node, depth)
        };
        Expr {
            at,
            outer,
            has_parameter: holds(&self.parameters, at),
            has_name: holds(&self.columns, at),
            says,
        }
    }

    /// An `AND`, an `OR` or a `NOT` in what an aggregate is given (`COUNT(CASE(a == 1 AND b, 1,
    /// null))`) and in the condition of one that is computed with (`COUNT(*) + 1 WHERE …`).
    /// There the engine only puts it in its canonical form: `NOT (a AND b)` is `NOT a OR NOT
    /// b`, a side that says the same as another is gone, and `n == 1` beside `n != 1` is false,
    /// in an `OR` true. So `NOT (n == 1 AND n == 2)` is null for a null `n` there, and true
    /// anywhere else. Measured on 9.5.6. None for what has no `AND` and no `OR`.
    // unproved(library): it walks a `rowan` node
    fn inside(&self, node: &SyntaxNode, depth: usize) -> Option<Expr> {
        let (of, _) = self.without_nots(node, false);
        // `NOT n NOT IN (1, null)` is `n IN (1, null)`.
        let is_some = is_logic(&of) || lists_null(&of) && denied(&bare(node)).is_some();
        (depth <= DEEPEST && is_some).then(|| self.canonical(node, false, depth))
    }

    /// What the `NOT`s and the parentheses of a part stand before, and whether it is denied.
    // unproved(library): it walks a `rowan` node
    fn without_nots(&self, node: &SyntaxNode, is_not: bool) -> (SyntaxNode, bool) {
        let (mut of, mut is_not) = (bare(node), is_not);
        while let Some(next) = denied(&of) {
            self.simplified.borrow_mut().push(at(&of));
            (of, is_not) = (next, !is_not);
        }
        (of, is_not)
    }

    /// An expression, or with `is_not` what denies it, in the canonical form of the engine.
    // unproved(library): it walks a `rowan` node
    fn canonical(&self, node: &SyntaxNode, is_not: bool, depth: usize) -> Expr {
        let here = at(node);
        let (of, is_not) = self.without_nots(node, is_not);
        if depth > DEEPEST || !is_logic(&of) {
            // `NOT n NOT IN (1, null)` is `n IN (1, null)` here, and no null yet.
            if is_not && depth <= DEEPEST && has(&of, K::NOT_KW) && lists_null(&of) {
                let here = at(&of);
                return Expr {
                    at: here,
                    outer: here,
                    has_parameter: holds(&self.parameters, here),
                    has_name: holds(&self.columns, here),
                    says: self.within_of(&of, is_not, depth),
                };
            }
            let mut of = self.expr(&of, depth);
            if is_not {
                self.null_under_not(&mut of, false);
                return denying(of);
            }
            return of;
        }
        let is_and = (of.kind() == K::AND_EXPRESSION) != is_not;
        let mut sides: Vec<(SyntaxNode, bool)> = Vec::new();
        let mut stack = vec![(of, is_not)];
        while let Some((part, is_not)) = stack.pop() {
            let (part, is_not) = self.without_nots(&part, is_not);
            if is_logic(&part) && ((part.kind() == K::AND_EXPRESSION) != is_not) == is_and {
                self.simplified.borrow_mut().push(at(&part));
                let first = stack.len();
                stack.extend(part.children().map(|of| (of, is_not)));
                if let Some(next) = stack.get_mut(first..) {
                    next.reverse();
                }
            } else if let Some(only) = self.only_side(&part, is_not, depth) {
                self.simplified.borrow_mut().push(at(&part));
                stack.push(only);
            } else {
                sides.push((part, is_not));
            }
        }
        self.without_wider(&mut sides);
        let takers = self.takers(&sides);
        let mut tests: Vec<Test<'_>> = Vec::new();
        let mut parts = Vec::new();
        for (side, is_not) in sides {
            if side.kind() == K::BOOLEAN {
                self.dropped.borrow_mut().push(at(&side));
                let value = self.text(&side).eq_ignore_ascii_case("true") != is_not;
                if value == is_and {
                    continue;
                }
                self.dropped.borrow_mut().push(here);
                return made(here, Says::Bool(value));
            }
            let test = self.test(&side, is_not);
            let settles = |seen: &&Test<'_>| {
                let denies = seen.is_not != test.is_not;
                seen.is_of(&test)
                    && (!denies || test.has_constant && (is_and || !is_taken(seen, &test, &takers)))
            };
            let is_denied = |seen: &&Test<'_>| seen.is_not != test.is_not && settles(seen);
            let seen = tests.iter().find(is_denied);
            if let Some(seen) = seen.or_else(|| tests.iter().find(settles)) {
                self.dropped.borrow_mut().push(at(&side));
                if seen.is_not == test.is_not {
                    // The engine may settle the one where it does not settle the other.
                    if tests.len() < MOST_SIDES {
                        tests.push(test);
                    }
                    continue;
                }
                self.dropped.borrow_mut().push(here);
                return made(here, Says::Bool(!is_and));
            }
            if tests.len() < MOST_SIDES {
                tests.push(test);
            }
            parts.push(self.canonical(&side, is_not, depth + 1));
        }
        if parts.len() < 2 {
            let one = parts.pop();
            return one.unwrap_or_else(|| made(here, Says::Bool(is_and)));
        }
        Expr {
            at: here,
            outer: here,
            has_parameter: holds(&self.parameters, here),
            has_name: holds(&self.columns, here),
            says: if is_and {
                Says::All(parts)
            } else {
                Says::Any(parts)
            },
        }
    }

    /// What the sides of an `OR` say of which the engine makes one before it solves a sum, and
    /// the values of which a test is taken into each: `n < 3` takes `n == 2`, and `n == 1` and
    /// `n IN (1, 3)` make one `IN` with it.
    // unproved(library): it walks `rowan` nodes
    fn takers(&self, sides: &[(SyntaxNode, bool)]) -> Vec<Taker<'_>> {
        let mut takers = Vec::new();
        for (side, is_not) in sides {
            if side.kind() == K::IN_EXPRESSION && has(side, K::NOT_KW) == *is_not {
                let parts: Vec<SyntaxNode> = side.children().map(|of| bare(&of)).collect();
                let Some((of, values)) = parts.split_first() else {
                    continue;
                };
                let values = values.iter().filter_map(|of| self.whole(of));
                takers.extend(values.flat_map(|value| all_but(self.said(of), value, false)));
            } else if let Some((op, of, value)) = self.written(side) {
                let (least, most) = match op {
                    Compare::Eq | Compare::Ne => {
                        let is_other = (op == Compare::Ne) != *is_not;
                        takers.extend(all_but(of, value, is_other));
                        continue;
                    }
                    Compare::Lt | Compare::Le if !is_not => (i64::MIN, value),
                    Compare::Gt | Compare::Ge if *is_not => (i64::MIN, value),
                    _ => (value, i64::MAX),
                };
                takers.push(Taker {
                    of,
                    least,
                    most,
                    is_bound: true,
                });
            }
        }
        takers
    }

    /// The whole number that a node writes: `2.0` is 2 beside one.
    // unproved(library): it reads the query's text
    fn whole(&self, of: &SyntaxNode) -> Option<i64> {
        let text = matches!(of.kind(), K::NUMBER | K::UNARY_EXPRESSION).then(|| self.text(of))?;
        let text = text.replace(' ', "");
        text.strip_suffix(".0").unwrap_or(&text).parse().ok()
    }

    /// Takes away each side that another is a part of: `(l OR t) AND t` is `t`, also where `l` is
    /// a list, for which the `OR` would be null. Measured on 9.5.6.
    // unproved(library): it walks `rowan` nodes
    fn without_wider(&self, sides: &mut Vec<(SyntaxNode, bool)>) {
        if !sides.iter().any(|(side, _)| is_logic(side)) {
            return;
        }
        let is_one = |(side, _): &&(SyntaxNode, bool)| !is_logic(side);
        let plain: Vec<_> = sides
            .iter()
            .filter(is_one)
            .take(MOST_SIDES)
            .cloned()
            .collect();
        let plain: Vec<Test<'_>> = plain
            .iter()
            .map(|(of, is_not)| self.test(of, *is_not))
            .collect();
        sides.retain(|(side, is_not)| {
            let is_wider = is_logic(side)
                && chain(side, side.kind())
                    .iter()
                    .take(MOST_SIDES)
                    .any(|part| {
                        let (of, denies) = plainly(part);
                        let test = self.test(&of, denies != *is_not);
                        let mut plain = plain.iter();
                        !is_logic(&of)
                            && plain.any(|one| one.is_of(&test) && one.is_not == test.is_not)
                    });
            if is_wider {
                self.dropped.borrow_mut().push(at(side));
            }
            !is_wider
        });
    }

    /// The one side that an `AND` or an `OR` comes to, if it does: `n == 2 AND true`, and
    /// `n == 2 AND n == 2`. The engine works the innermost out first, so what stands around it
    /// is beside that side.
    // unproved(library): it walks a `rowan` node
    fn only_side(
        &self,
        node: &SyntaxNode,
        is_not: bool,
        depth: usize,
    ) -> Option<(SyntaxNode, bool)> {
        if depth > DEEPEST || !is_logic(node) {
            return None;
        }
        let is_and = (node.kind() == K::AND_EXPRESSION) != is_not;
        let (mut gone, mut left, mut written) = (Vec::new(), Vec::new(), Vec::new());
        for side in chain(node, node.kind()) {
            let (of, denies) = plainly(&side);
            let denies = denies != is_not;
            if of.kind() == K::BOOLEAN {
                if (self.text(&of).eq_ignore_ascii_case("true") != denies) != is_and {
                    return None;
                }
                gone.push(at(&bare(&side)));
                continue;
            }
            let of = self.only_side(&of, denies, depth + 1);
            left.push(of.unwrap_or_else(|| {
                let (of, denies) = plainly(&side);
                (of, denies != is_not)
            }));
            written.push(bare(&side));
        }
        let one = {
            let mut tests = left.iter().map(|(of, denies)| self.test(of, *denies));
            let first = tests.next()?;
            if tests.all(|test| first.is_of(&test) && first.is_not == test.is_not) {
                0
            } else if is_and {
                self.value_within(&left)?
            } else {
                return None;
            }
        };
        let side = written.remove(one);
        gone.extend(written.iter().map(at));
        self.dropped.borrow_mut().extend(gone);
        let only = left.swap_remove(one);
        // The side itself stays, and what it stands in goes.
        let nots = std::iter::successors(denied(&side), denied).map(|of| at(&of));
        let passed = std::iter::once(at(&side)).chain(nots);
        let passed = passed.filter(|part| *part != at(&only.0));
        self.simplified.borrow_mut().extend(passed);
        Some(only)
    }

    /// What a side of an `AND` or an `OR` tests.
    // unproved(library): it walks a `rowan` node
    fn test(&self, side: &SyntaxNode, is_not: bool) -> Test<'_> {
        if let Some((op, left, value)) = self.valued(side)
            && let Some(is_other) = match op {
                Compare::Eq => Some(false),
                Compare::Ne => Some(true),
                _ => None,
            }
            // `NOT n IN (2, 2)` is no `n != 2`.
            && (side.kind() == K::COMPARISON || !is_not)
        {
            return Test {
                left,
                right: &[],
                is_not: is_other != is_not,
                is_equal: true,
                has_constant: true,
                has_parameter: false,
                value: Some(value),
                written: self.written(side).map(|(_, of, value)| (of, value)),
                is_in: side.kind() == K::IN_EXPRESSION,
            };
        }
        let compared = (side.kind() == K::COMPARISON).then(|| compares(side));
        let mut of = side.children().map(|of| self.words(at(&bare(&of))));
        let two = match compared {
            Some(Compare::Eq) => of.next().zip(of.next()).map(|of| (of, is_not)),
            Some(Compare::Ne) => of.next().zip(of.next()).map(|of| (of, !is_not)),
            _ => None,
        };
        let has_parameter = holds(&self.parameters, at(side));
        let has_constant = side.children().any(|of| !holds(&self.columns, at(&of)));
        let ((left, right), is_not, is_equal) = match two {
            Some((of, is_not)) => (of, is_not, true),
            None => ((self.said(side), &[][..]), is_not, false),
        };
        Test {
            left,
            right,
            is_not,
            is_equal,
            has_constant,
            has_parameter,
            value: None,
            written: None,
            is_in: false,
        }
    }

    /// The `n == 2` beside an `n IN (2, 2)` in an `OR`: the engine makes one `IN` of the two,
    /// which is `n == 2` (`CombineDisjunctions.java`). By itself such an `IN` stays one.
    // unproved(library): it walks `rowan` nodes
    fn equal_beside(&self, node: &SyntaxNode) -> Option<SyntaxNode> {
        let (_, of, value) = (node.kind() == K::IN_EXPRESSION).then(|| self.valued(node))??;
        let around = node.ancestors().skip(1);
        let around = around
            .take_while(|of| matches!(of.kind(), K::PARENTHESIZED_EXPRESSION | K::OR_EXPRESSION));
        let whole = around.filter(|of| of.kind() == K::OR_EXPRESSION).last()?;
        let sides = chain(&whole, K::OR_EXPRESSION);
        sides.into_iter().take(MOST_SIDES).find(|side| {
            side.kind() == K::COMPARISON && self.valued(side) == Some((Compare::Eq, of, value))
        })
    }

    /// The comparison with a whole number that a side is to the engine, and of what: `3 > n`,
    /// `n + 1 == 3` and `n IN (2, 2)`.
    // unproved(library): it walks a `rowan` node
    fn valued(&self, side: &SyntaxNode) -> Option<(Compare, &[Word<'_>], i64)> {
        let written = self.written(side)?;
        if side.kind() == K::IN_EXPRESSION || !side.children().any(|of| is_sum(&bare(&of))) {
            return Some(written);
        }
        let of = solved(&self.expr(side, DEEPEST.saturating_sub(MATCH)))?;
        let Says::Compare(op, left, right) = &of.says else {
            return None;
        };
        Some((*op, self.words(left.at), whole(right)?))
    }

    /// The same, with a sum as the query writes it: for `3 == n + 1` what is compared is `n + 1`.
    // unproved(library): it walks a `rowan` node
    fn written(&self, side: &SyntaxNode) -> Option<(Compare, &[Word<'_>], i64)> {
        if holds(&self.parameters, at(side)) {
            return None;
        }
        let parts: Vec<SyntaxNode> = side.children().map(|of| bare(&of)).collect();
        if side.kind() == K::IN_EXPRESSION && !has(side, K::NOT_KW) {
            let (of, values) = parts.split_first()?;
            let value = self.whole(values.first()?)?;
            let is_one = values.iter().all(|of| self.whole(of) == Some(value));
            return is_one.then(|| (Compare::Eq, self.said(of), value));
        }
        let [left, right] = parts.as_slice() else {
            return None;
        };
        if side.kind() != K::COMPARISON {
            return None;
        }
        let op = compares(side);
        match (self.whole(left), self.whole(right)) {
            (None, Some(value)) => Some((op, self.said(left), value)),
            (Some(value), None) => Some((turned(op), self.said(right), value)),
            _ => None,
        }
    }

    /// The one of these sides of an `AND` that tests for a value, where the others are bounds
    /// that the value keeps: `n < 3 AND n == 2` is `n == 2`.
    // unproved(library): it walks `rowan` nodes
    fn value_within(&self, sides: &[(SyntaxNode, bool)]) -> Option<usize> {
        let tests = sides.iter().map(|(side, denies)| {
            let (op, of, value) = self.valued(side)?;
            let is_in = side.kind() == K::IN_EXPRESSION;
            let op = match op {
                of if !denies => of,
                Compare::Eq => Compare::Ne,
                Compare::Ne => Compare::Eq,
                Compare::Lt => Compare::Ge,
                Compare::Le => Compare::Gt,
                Compare::Gt => Compare::Le,
                Compare::Ge => Compare::Lt,
            };
            (!is_in).then_some((op, of, value))
        });
        let tests = tests.collect::<Option<Vec<_>>>()?;
        let one = tests.iter().position(|(op, ..)| *op == Compare::Eq)?;
        let (_, of, value) = tests.get(one)?;
        let keeps = tests.iter().all(|(op, other, bound)| {
            other == of
                && match op {
                    Compare::Eq => value == bound,
                    Compare::Lt => value < bound,
                    Compare::Le => value <= bound,
                    Compare::Gt => value > bound,
                    Compare::Ge => value >= bound,
                    Compare::Ne => false,
                }
        });
        keeps.then_some(one)
    }

    /// The parts of an `AND`, where two that compare one thing are each written as the
    /// comparison that Elasticsearch makes of them before it looks for a contradiction:
    /// `NOT n != 2` and `n == 2 OR false` are `n == 2` beside `n == 1`. Measured on 9.5.6.
    // unproved(library): it compares tokens of the query
    fn with_plain_tests(&self, parts: Vec<Expr>) -> Vec<Expr> {
        if parts.len() > MOST_SIDES || !parts.iter().any(|part| is_wrapped(&part.says)) {
            return parts;
        }
        let plain: Vec<Option<Expr>> = parts.iter().map(|part| self.plain_test(part)).collect();
        let compared = |of: &Option<Expr>| match of.as_ref().map(|of| &of.says) {
            Some(Says::Compare(_, left, right)) => {
                let sides = [left, right].into_iter().filter(|side| side.has_name);
                sides.map(|side| self.words(side.at)).collect()
            }
            _ => Vec::new(),
        };
        let all: Vec<Vec<_>> = plain.iter().map(compared).collect();
        let is_shared = |n: usize, mine: &[&[Word<'_>]]| {
            let mut others = all.iter().enumerate().filter(|(m, _)| *m != n);
            others.any(|(_, of)| of.iter().any(|one| mine.contains(one)))
        };
        let parts = parts.into_iter().zip(plain).zip(&all).enumerate();
        parts
            .map(|(n, ((part, plain), mine))| match plain {
                Some(plain) if is_wrapped(&part.says) && is_shared(n, mine) => {
                    self.note_wrapped(&part);
                    plain
                }
                _ => part,
            })
            .collect()
    }

    /// Notes the `AND`, `OR` and `NOT` around the one comparison that a part comes to.
    // unproved(library): only the reader reads it
    fn note_wrapped(&self, of: &Expr) {
        match &of.says {
            Says::Not(inner) => {
                self.simplified.borrow_mut().push(of.at);
                self.note_wrapped(inner);
            }
            Says::All(parts) | Says::Any(parts) => {
                self.simplified.borrow_mut().push(of.at);
                let mut tests = parts
                    .iter()
                    .filter(|part| !matches!(part.says, Says::Bool(_)));
                if let Some(first) = tests.next() {
                    self.note_wrapped(first);
                }
                // The others repeat it.
                self.dropped.borrow_mut().extend(tests.map(|test| test.at));
            }
            _ => {}
        }
    }

    /// The comparison that a part comes to, if it is one: without a `NOT` before it, and
    /// without the constants and the repetitions beside it.
    // unproved(library): it compares tokens of the query
    fn plain_test(&self, of: &Expr) -> Option<Expr> {
        let says = match &of.says {
            Says::Compare(..) => of.says.clone(),
            Says::Not(inner) => match self.plain_test(inner)?.says {
                Says::Compare(op, left, right) => Says::Compare(negated(op)?, left, right),
                _ => return None,
            },
            Says::All(parts) | Says::Any(parts) => {
                let gives_back = Says::Bool(matches!(of.says, Says::All(_)));
                let tests = parts.iter().filter(|part| part.says != gives_back);
                let tests: Option<Vec<Expr>> = tests.map(|part| self.plain_test(part)).collect();
                let tests = tests?;
                let (first, others) = tests.split_first()?;
                if others.iter().any(|other| !self.is_one_test(first, other)) {
                    return None;
                }
                first.says.clone()
            }
            _ => return None,
        };
        Some(Expr { says, ..of.clone() })
    }

    /// Whether two comparisons are written alike.
    // unproved(library): it compares tokens of the query
    fn is_one_test(&self, one: &Expr, other: &Expr) -> bool {
        match (&one.says, &other.says) {
            (Says::Compare(a, left, right), Says::Compare(b, of, to)) => {
                a == b
                    && !one.has_parameter
                    && self.words(left.at) == self.words(of.at)
                    && self.words(right.at) == self.words(to.at)
            }
            _ => false,
        }
    }

    /// The tokens at a place, without its spaces and comments, and its keywords in one case.
    fn words(&self, at: ByteSpan) -> &[Word<'_>] {
        self.words.get(self.place(at)).unwrap_or_default()
    }

    /// An `AND` or an `OR` of which a side can be a list of booleans, or in a `WHERE` one that
    /// [`has_null`](Self::has_null): without the sides that Elasticsearch drops first, and each
    /// other two together as the parentheses put them. None for one without such a side, where
    /// neither changes what it is, and for one that is the same then.
    // unproved(library): it walks a `rowan` node
    fn beside_a_list(&self, node: &SyntaxNode, depth: usize, is_where: bool) -> Option<Expr> {
        let is_some = is_logic(node) || is_where && denied(node).is_some();
        if depth > DEEPEST || !is_some {
            return None;
        }
        // The sides of one that was looked at already are in it.
        let around = node.ancestors().skip(1);
        let mut around = around
            .skip_while(|of| matches!(of.kind(), K::PARENTHESIZED_EXPRESSION | K::NOT_EXPRESSION));
        if !around.next().is_some_and(|of| is_logic(&of)) && self.has_no_rule(&[node], MANY) {
            return Some(self.unsaid(node, at(node), depth));
        }
        let (sides, around) = every_side(node);
        if sides.len() > MOST_SIDES
            || !(sides.iter().any(can_be_list)
                || is_where && self.has_null(node)
                || self.has_common(node)
                || self.has_settled(node))
        {
            return None;
        }
        self.simplify(node, &sides, around, depth, is_where)
    }

    /// Whether conditions that all have to hold ask for the null of one thing this often, and in
    /// two spellings, `n IS NOT NULL` and `NOT n IS NULL`, that meet in an `AND`. What the engine
    /// makes of that depends on the order in which its rules meet the tests
    /// (`PropagateNullable.java` and `BooleanSimplification.java`), and no rule gave it for every
    /// order that was measured.
    // unproved(library): it walks `rowan` nodes
    fn has_no_rule(&self, conditions: &[&SyntaxNode], most: usize) -> bool {
        let mut tests: BTreeMap<Vec<&str>, Vec<NullTest>> = BTreeMap::new();
        // The conditions hold together.
        let mut logic = vec![Logic {
            around: 0,
            depth: 0,
            is_and: true,
            nots: 0,
        }];
        for condition in conditions {
            // Each part with what is nearest around it, the `NOT`s before it and all around it,
            // and for how many a test there counts.
            let mut stack = vec![((*condition).clone(), 0, 0_usize, 0_usize, 1)];
            while let Some((part, around, near, nots, counts)) = stack.pop() {
                match part.kind() {
                    K::PARENTHESIZED_EXPRESSION => {
                        let inner = part.children();
                        stack.extend(inner.map(|of| (of, around, near, nots, counts)));
                        continue;
                    }
                    K::NOT_EXPRESSION => {
                        let inner = part.children();
                        stack.extend(inner.map(|of| (of, around, near + 1, nots + 1, counts)));
                        continue;
                    }
                    // What a function or a subquery asks is no side of the condition.
                    K::FUNCTION_CALL | K::FROM_COMMAND | K::IN_EXPRESSION => continue,
                    _ => {}
                }
                let thing = part.children().next().map(|of| bare(&of));
                if let Some(of) = thing.filter(|_| part.kind() == K::IS_NULL_EXPRESSION) {
                    let (words, is_copy) = self.first_of(&of);
                    let is_twice = is_copy || of.kind() != K::QUALIFIED_NAME || near > 1;
                    let is_value = has(&part, K::NOT_KW);
                    tests.entry(words).or_default().push(NullTest {
                        says: (is_value, near % 2 == 1),
                        all_say: (is_value, nots % 2 == 1),
                        logic: around,
                        counts: if is_twice { 2 } else { counts },
                    });
                }
                let mut inner = around;
                if is_logic(&part) {
                    inner = logic.len();
                    logic.push(Logic {
                        around,
                        depth: logic.get(around).map_or(0, |of| of.depth) + 1,
                        is_and: part.kind() == K::AND_EXPRESSION,
                        nots,
                    });
                }
                let sides: Vec<SyntaxNode> = part.children().collect();
                let counts = 1 + usize::from(sides.iter().rev().any(|of| is_constant(of, 0)));
                stack.extend(sides.into_iter().map(|of| (of, inner, 0, nots, counts)));
            }
        }
        tests.values().any(|all| {
            let count: usize = all.iter().map(|of| of.counts).sum();
            if count < most {
                return false;
            }
            // Over several conditions the order matters also for one spelling with a `NOT`.
            if conditions.len() > 1 && all.len() >= MANY && all.iter().any(|of| of.says.1) {
                return true;
            }
            if !NullTest::are_mixed(all) {
                return false;
            }
            all.len() > MOST_SIDES
                || all.iter().enumerate().any(|(n, one)| {
                    let mut others = all.iter().skip(n + 1);
                    others.any(|other| one.is_otherwise(other) && one.meets(other, &logic))
                })
        })
    }

    /// The words of the column that a part is a copy of where it stands, or its own, and whether it
    /// is a copy.
    // unproved(library): it reads a `rowan` node
    fn first_of(&self, of: &SyntaxNode) -> (Vec<&str>, bool) {
        let own = self.said(of).iter().map(|(_, text)| *text).collect();
        match first_at(&self.copies, &own, at(of).start) {
            Some((first, is_copy)) => (first.clone(), is_copy),
            None => (own, false),
        }
    }

    /// Whether one of the conditions says that a column is null and another, with a `NOT`, reads
    /// that column: the engine puts the null there, and no row passes `NOT (n == 1 AND t)` then.
    /// With `is_read` only where one is a copy of the other, since the rest is read.
    // unproved(library): it walks `rowan` nodes
    fn tells_null(&self, conditions: &[&SyntaxNode], is_read: bool) -> bool {
        let mut nulls: BTreeMap<Vec<&str>, Vec<(usize, &[Word<'_>])>> = BTreeMap::new();
        for (n, condition) in conditions.iter().enumerate() {
            for side in each_of(condition) {
                let (mut side, mut is_value) = (bare(&side), false);
                while let Some(of) = denied(&side) {
                    (side, is_value) = (bare(&of), !is_value);
                }
                is_value ^= has(&side, K::NOT_KW);
                let thing = side.children().next().map(|of| bare(&of));
                if let Some(of) =
                    thing.filter(|_| side.kind() == K::IS_NULL_EXPRESSION && !is_value)
                {
                    let said = (n, self.said(&of));
                    nulls.entry(self.first_of(&of).0).or_default().push(said);
                }
            }
        }
        // Without an `AND` or an `OR` under the `NOT` a null is the answer either way.
        let is_part = |of: SyntaxNode| denied(&of).is_some_and(|of| is_logic(&of));
        let reads = conditions.iter().enumerate();
        let mut reads = reads.filter(|(_, of)| !nulls.is_empty() && of.descendants().any(is_part));
        reads.any(|(n, condition)| {
            own_names(condition).iter().any(|name| {
                let is_tested = name.parent().map(|of| of.kind()) == Some(K::IS_NULL_EXPRESSION);
                let told = nulls.get(&self.first_of(name).0);
                !is_tested
                    && told
                        .into_iter()
                        .flatten()
                        .any(|(of, said)| *of != n && !(is_read && *said == self.said(name)))
            })
        })
    }

    /// Notes that conditions in a row are asked of the engine, each by the text of them all: what
    /// one of them does depends on the others. Those before an `INLINE STATS` are read already.
    // unproved(library): it reads `rowan` nodes
    fn ask(&self, run: &[(&SyntaxNode, bool)]) {
        let (Some((first, _)), Some((last, _))) = (run.first(), run.last()) else {
            return;
        };
        let text = ByteSpan::new(at(first).start, at(last).end);
        let asked = run.iter().filter(|(_, is_read)| !is_read);
        let places = asked.map(|(of, _)| ((at(of).start, at(of).end), text));
        self.unsaid.borrow_mut().extend(places);
    }

    /// Asks the engine for the conditions of the aggregates of a `STATS` without `BY`, and for
    /// those before it, where no rule says what it makes of them: what the aggregates share is one
    /// of those to the engine (`ExtractAggregateCommonFilter.java`).
    // unproved(library): it walks `rowan` nodes
    fn ask_with_stats(&self, run: &[Together], command: &SyntaxNode) {
        let (own, shared) = self.own_conditions(command);
        if run.is_empty() || shared.is_empty() {
            return;
        }
        let before = run.iter().map(|one| (&one.condition, one.is_counted));
        let before: Vec<(&SyntaxNode, bool)> = before.collect();
        let conditions = before.iter().map(|(of, _)| *of).chain(&shared);
        let conditions: Vec<&SyntaxNode> = conditions.collect();
        if self.has_no_rule(&conditions, 2) || self.tells_null(&conditions, false) {
            // Each by a text of its own: another aggregate has another answer.
            for of in &own {
                let read = before.iter().map(|(of, _)| (*of, true));
                self.ask(&read.chain([(of, false)]).collect::<Vec<_>>());
            }
            // Those before by the text up to the aggregates where these have one answer, which is
            // theirs, and by their own where they have several.
            let last = own.last().filter(|last| {
                let mut all = own.iter();
                all.all(|of| self.said(of) == self.said(last))
            });
            let last = last.map(|of| (of, true));
            self.ask(&before.iter().copied().chain(last).collect::<Vec<_>>());
        }
    }

    /// The conditions of the aggregates of a `STATS` without `BY`, and the sides of an `AND` that
    /// all of them have.
    // unproved(library): it walks `rowan` nodes
    fn own_conditions(&self, command: &SyntaxNode) -> (Vec<SyntaxNode>, Vec<SyntaxNode>) {
        let own = command.children().map(|of| own_condition(&of));
        let own: Option<Vec<SyntaxNode>> = own.collect();
        let own = own.filter(|_| !has(command, K::BY_KW)).unwrap_or_default();
        let Some((first, rest)) = own.split_first() else {
            return (Vec::new(), Vec::new());
        };
        if rest.iter().all(|of| self.said(of) == self.said(first)) {
            let shared = vec![first.clone()];
            return (own, shared);
        }
        let mut shared = each_of(first);
        for of in rest {
            let sides = each_of(of);
            let sides: BTreeSet<&[Word<'_>]> = sides.iter().map(|of| self.said(of)).collect();
            shared.retain(|of| sides.contains(self.said(of)));
        }
        (own, shared)
    }

    /// Asks the engine for the `WHERE`s around and in the branches of a `FORK` and the subqueries
    /// of a `FROM`, where no rule says what it makes of them: it puts one after them into each.
    /// Each is asked by its own text, since another branch has another answer.
    // unproved(library): it walks `rowan` nodes
    fn ask_over_branches(&self, pipeline: &SyntaxNode) {
        let is_branched = pipeline.children().any(|of| {
            of.kind() == K::FORK_COMMAND
                || of.kind() == K::FROM_COMMAND
                    && of.children().any(|of| of.kind() == K::SOURCE_SUBQUERY)
        });
        if !is_branched {
            return;
        }
        let (mut all, mut of_stats) = (Vec::new(), Vec::new());
        let mut stack = vec![pipeline.clone()];
        while let Some(of) = stack.pop() {
            match of.kind() {
                K::WHERE_COMMAND => all.extend(of.children().next()),
                K::STATS_COMMAND => {
                    let (own, shared) = self.own_conditions(&of);
                    of_stats.extend(own.into_iter().filter(|_| !shared.is_empty()));
                    all.extend(shared);
                }
                _ => stack.extend(of.children()),
            }
        }
        let conditions: Vec<&SyntaxNode> = all.iter().collect();
        let tells_null = self.tells_null(&conditions, false);
        if tells_null || self.has_no_rule(&conditions, 2) {
            for of in all.iter().chain(&of_stats) {
                let mut parts = of.descendants();
                if parts.any(|of| {
                    of.kind() == K::IS_NULL_EXPRESSION
                        || tells_null && of.kind() == K::NOT_EXPRESSION
                }) {
                    self.ask(&[(of, false)]);
                }
            }
        }
    }

    /// A condition that only the engine can answer: it is asked by a text. A side with a subquery
    /// is read, since the text and the row don't say what is in it.
    // unproved(library): it reads a `rowan` node
    fn unsaid(&self, node: &SyntaxNode, text: ByteSpan, depth: usize) -> Expr {
        let of = bare(node);
        let here = at(&of);
        let has_query = |of: &SyntaxNode| of.descendants().any(|of| of.kind() == K::FROM_COMMAND);
        let (at, says) = if depth > DEEPEST || !has_query(&of) {
            (text, Says::Deep)
        } else if let Some(of) = denied(&of) {
            let of = self.unsaid(&of, at(&bare(&of)), depth + 1);
            (here, Says::Not(Box::new(of)))
        } else if is_logic(&of) {
            let sides = chain(&of, of.kind());
            let read = |side: &SyntaxNode| self.unsaid(side, at(side), depth + 1);
            let parts: Vec<Expr> = sides.iter().map(read).collect();
            let says = match of.kind() {
                K::AND_EXPRESSION => Says::All(parts),
                _ => Says::Any(parts),
            };
            (here, says)
        } else {
            return self.expr(&of, depth);
        };
        Expr {
            at,
            outer: at,
            has_parameter: holds(&self.parameters, at),
            has_name: holds(&self.columns, at),
            says,
        }
    }

    /// Whether the sides of an `AND` in a condition are `OR`s with one side the same, or the other
    /// way round. The engine takes it out of them: of `(a OR n == 1) AND (n == 2 OR a)` it makes
    /// `a OR (n == 1 AND n == 2)`, which is never null.
    // unproved(library): it walks a `rowan` node
    fn has_common(&self, node: &SyntaxNode) -> bool {
        let mut stack = vec![bare(node)];
        while let Some(part) = stack.pop() {
            if let Some(of) = denied(&part) {
                stack.push(bare(&of));
            } else if is_logic(&part) {
                let sides = chain(&part, part.kind());
                let other = match part.kind() {
                    K::AND_EXPRESSION => K::OR_EXPRESSION,
                    _ => K::AND_EXPRESSION,
                };
                let mut each = sides.iter().map(|side| match side.kind() {
                    kind if kind == other => chain(side, other),
                    _ => Vec::new(),
                });
                let first = each.next().unwrap_or_default();
                let mut common: Vec<&[Word<'_>]> = first.iter().map(|of| self.said(of)).collect();
                for side in each {
                    common.retain(|of| side.iter().any(|one| self.said(one) == *of));
                }
                if sides.len() > 1 && !common.is_empty() {
                    return true;
                }
                stack.extend(sides);
            }
        }
        false
    }

    /// Whether a side of a condition gives null to a function or a list, or an `AND` in it asks
    /// for the null of a column that another side reads. The engine makes `n == 1` beside
    /// `n IS NULL` null, and in a `WHERE` an `AND` with a null is null: no row passes
    /// `NOT (n IS NULL AND n == 1)` (`PropagateNullable.java`, and then `PruneFilters.java`).
    // unproved(library): it walks a `rowan` node
    fn has_null(&self, node: &SyntaxNode) -> bool {
        let mut stack = vec![node.clone()];
        while let Some(part) = stack.pop() {
            let part = bare(&part);
            if let Some(of) = denied(&part) {
                stack.push(of);
                continue;
            }
            if !is_logic(&part) {
                continue;
            }
            let sides = chain(&part, part.kind());
            // The translation finds a null itself, but for one that a function or a list is given.
            let says_null = |side: &SyntaxNode| {
                let mut nulls = side.descendants().filter(|of| of.kind() == K::NULL);
                nulls.any(|of| {
                    let around = of.parent().map(|of| of.kind());
                    matches!(around, Some(K::FUNCTION_CALL | K::IN_EXPRESSION))
                })
            };
            if sides.iter().any(|side| !is_logic(side) && says_null(side)) {
                return true;
            }
            // Also one in an `OR`: of `(a OR n IS NULL) AND (n == 1 OR a)` the engine makes
            // `a OR (n IS NULL AND n == 1)`.
            let asked = sides.iter().enumerate().flat_map(|(n, side)| {
                let tests = if side.kind() == K::OR_EXPRESSION {
                    chain(side, K::OR_EXPRESSION)
                } else {
                    vec![side.clone()]
                };
                tests.into_iter().filter_map(move |side| {
                    let of = side.children().next().map(|of| bare(&of))?;
                    let is_it = side.kind() == K::IS_NULL_EXPRESSION && !has(&side, K::NOT_KW);
                    is_it.then(|| (n, self.words(at(&of))))
                })
            });
            let is_read = |(n, name): (usize, &[Word<'_>])| {
                sides.iter().enumerate().any(|(m, side)| {
                    let words = self.words(at(side));
                    m != n && words.windows(name.len().max(1)).any(|of| of == name)
                })
            };
            if part.kind() == K::AND_EXPRESSION && asked.into_iter().any(is_read) {
                return true;
            }
            stack.extend(sides);
        }
        false
    }

    /// Whether an `AND` in a condition asks for the null of one column twice, as `n IS NOT NULL`
    /// and as `NOT n IS NULL`, of which the engine leaves none beside a third side; or compares
    /// something with a constant and a sum or product of it with another, as `n == 3` and
    /// `n + 1 == 3`, which is `n == 2` to the engine (`SimplifyComparisonsArithmetics.java`).
    // unproved(library): it walks a `rowan` node
    fn has_settled(&self, node: &SyntaxNode) -> bool {
        let mut stack = vec![node.clone()];
        while let Some(part) = stack.pop() {
            let part = bare(&part);
            if let Some(of) = denied(&part) {
                stack.push(of);
                continue;
            }
            if !is_logic(&part) {
                continue;
            }
            let sides = chain(&part, part.kind());
            if sides.iter().any(|side| self.equal_beside(side).is_some()) {
                return true;
            }
            if part.kind() == K::AND_EXPRESSION {
                let (mut tests, mut compared, mut has_sum) = (Vec::new(), 0, false);
                for side in &sides {
                    let (of, is_not) = plainly(side);
                    if of.kind() == K::COMPARISON {
                        compared += 1;
                        has_sum |= of.children().any(|of| is_sum(&bare(&of)));
                    } else if of.kind() == K::IS_NULL_EXPRESSION
                        && let Some(name) = of.children().next()
                    {
                        let asks = has(&of, K::NOT_KW) != is_not;
                        tests.push((self.words(at(&bare(&name))), asks, is_not));
                    }
                }
                let is_twice = tests.iter().enumerate().any(|(n, (name, asks, is_not))| {
                    let mut later = tests.iter().skip(n + 1);
                    later.any(|of| of.0 == *name && of.1 == *asks && of.2 != *is_not)
                });
                if has_sum && compared > 1 || is_twice {
                    return true;
                }
            }
            stack.extend(sides);
        }
        false
    }

    /// A condition that every aggregate of a `STATS` has among others, as Elasticsearch reads
    /// it in the `WHERE` that it makes of it: without the nulls of its `OR`s.
    // unproved(library): it walks a `rowan` node
    fn shared(&self, node: &SyntaxNode, depth: usize) -> Expr {
        let node = bare(node);
        if self.has_no_rule(&[&node], MANY) {
            return self.unsaid(&node, at(&node), depth);
        }
        let (sides, around) = every_side(&node);
        let is_some = depth <= DEEPEST && sides.len() <= MOST_SIDES && !around.is_empty();
        let of = is_some.then(|| self.simplify(&node, &sides, around, depth, true));
        let of = of.flatten().unwrap_or_else(|| self.expr(&node, depth));
        self.with_constants(of, &self.constants_before(&node), &node, depth)
    }

    /// A condition of these sides, as Elasticsearch writes it before it reads a row. None for
    /// one that it leaves as it is.
    // unproved(library): it walks a `rowan` node
    fn simplify(
        &self,
        node: &SyntaxNode,
        sides: &[SyntaxNode],
        around: Vec<ByteSpan>,
        depth: usize,
        is_where: bool,
    ) -> Option<Expr> {
        let mut told = Parts {
            reader: self,
            sides: Vec::new(),
            things: RefCell::new(Vec::new()),
            read: Vec::new(),
            asks_null: asks_null(node, at(node)),
        };
        let written = self.sides(node, &mut told, depth);
        let of = written.simplified(&mut told, is_where);
        if of == written && written.is_flat() {
            let read = told.read.into_iter();
            let read = read.map(|of| ((of.at.start, of.at.end), of));
            self.seen.borrow_mut().extend(read);
            return None;
        }
        self.simplified.borrow_mut().extend(around);
        let mut stay = Vec::new();
        of.numbers(&mut stay);
        let stay = stay.into_iter().filter_map(|n| told.sides.get(n));
        let stay: Vec<ByteSpan> = stay
            .filter(|part| part.from.is_none())
            .map(|part| part.of.at)
            .collect();
        let gone = sides.iter().map(at).filter(|side| !stay.contains(side));
        self.dropped.borrow_mut().extend(gone);
        // What stands around it takes it to be at the place where the query writes it.
        let of = self.side(&of, &told.sides, at(node));
        Some(Expr { at: at(node), ..of })
    }

    /// The sides of an `AND` or an `OR`: each that is none of both by its number in `told`,
    /// where those of the same words are one.
    // unproved(library): it walks a `rowan` node
    fn sides(&self, node: &SyntaxNode, told: &mut Parts<'_>, depth: usize) -> Sides {
        let node = bare(node);
        if is_logic(&node) {
            let and = node.kind() == K::AND_EXPRESSION;
            let sides: Vec<Sides> = node
                .children()
                .map(|n| self.sides(&n, told, depth + 1))
                .collect();
            let sides = sides.into_iter();
            return sides
                .reduce(|left, right| Sides::Two(and, Box::new(left), Box::new(right)))
                .unwrap_or(Sides::Constant(and));
        }
        if node.kind() == K::BOOLEAN {
            return Sides::Constant(self.text(&node).eq_ignore_ascii_case("true"));
        }
        if let Some(equal) = self.equal_beside(&node) {
            return self.sides(&equal, told, depth + 1);
        }
        if let Some(of) = denied(&node)
            && (is_logic(&of) || can_be_list(&of) || denied(&of).is_some())
        {
            // `NOT (NOT n == 3)` is `n == 3`, which another side may settle.
            let twice = denied(&bare(&of)).map(|of| bare(&of));
            if let Some(of) = twice.filter(|of| of.kind() == K::COMPARISON) {
                return self.sides(&of, told, depth + 1);
            }
            return Sides::Not(Box::new(self.sides(&of, told, depth + 1)));
        }
        let of = self.expr(&node, depth);
        told.read.push(of.clone());
        if let Says::IsNull(..) = &of.says {
            return Sides::One(told.null_test(of));
        }
        if let Says::Not(test) = &of.says
            && matches!(&test.says, Says::IsNull(of, _) if of.has_name)
        {
            return Sides::Denied(told.null_test(of));
        }
        // `NOT n != 1` is a test of one value too, and `n + 1 == 3` is `n == 2`.
        let plain = self.plain_test(&of).unwrap_or(of);
        let words = self.words(plain.at);
        let is_asked = told.asks_null.iter().any(|(within, of)| {
            let of = self.words(*of);
            within.start <= plain.at.start
                && plain.at.end <= within.end
                && words.windows(of.len().max(1)).any(|words| words == of)
        });
        let of = (!is_asked).then(|| solved(&plain)).flatten();
        Sides::One(told.number(of.unwrap_or(plain)))
    }

    /// Puts null for a column in an expression, and says whether the expression reads it.
    // unproved(library): it compares tokens of the query
    fn make_null(&self, of: &mut Expr, name: &[Word<'_>]) -> bool {
        if !of.has_name {
            return false;
        }
        if self.words(of.at) == name {
            of.says = Says::Null;
            of.has_name = false;
            return true;
        }
        let parts: Vec<&mut Expr> = match &mut of.says {
            Says::Minus(of) | Says::Cast(of, _) | Says::Not(of) | Says::IsNull(of, _) => vec![of],
            Says::Chain(first, rest) => {
                let rest = rest.iter_mut().map(|(_, of)| of);
                std::iter::once(&mut **first).chain(rest).collect()
            }
            Says::Call(call) => call.args.iter_mut().collect(),
            Says::All(parts) | Says::Any(parts) => parts.iter_mut().collect(),
            Says::Compare(_, left, right) | Says::Match(left, right) => vec![left, right],
            Says::In(of, _, values) => {
                let values = values.iter_mut();
                std::iter::once(&mut **of).chain(values).collect()
            }
            Says::Like(like) => vec![&mut like.of],
            _ => Vec::new(),
        };
        let mut is_read = false;
        for part in parts {
            is_read |= self.make_null(part, name);
        }
        is_read
    }

    /// The expression of some sides: one list for a chain from the left, and a part of its own
    /// for two that stand on the right of one.
    // unproved(library): it searches lists
    fn side(&self, of: &Sides, told: &[Part], within: ByteSpan) -> Expr {
        let (at, says) = match of {
            Sides::One(n) => match told.get(*n) {
                Some(part) => return part.of.clone(),
                None => (within, Says::Broken),
            },
            Sides::Denied(n) => match told.get(*n).map(|part| &part.of) {
                Some(of) => return of.clone(),
                None => (within, Says::Broken),
            },
            Sides::Constant(of) => (within, Says::Bool(*of)),
            Sides::Not(of) => {
                let (mut of, mut nots) = (&**of, 1_usize);
                while let Sides::Not(next) = of {
                    (of, nots) = (next, nots.saturating_add(1));
                }
                let mut of = self.side(of, told, within);
                self.null_under_not(&mut of, nots % 2 == 0);
                for _ in 1..nots {
                    of = made(of.outer, Says::Not(Box::new(of)));
                }
                (of.outer, Says::Not(Box::new(of)))
            }
            Sides::Two(and, ..) | Sides::Taken(_, _, and, ..) => {
                let chain = of.chain().into_iter();
                let parts: Vec<Expr> = chain.map(|side| self.side(side, told, within)).collect();
                let start = parts.iter().map(|part| part.outer.start).min();
                let end = parts.iter().map(|part| part.outer.end).max();
                let at = match (start, end) {
                    (Some(start), Some(end)) => ByteSpan::new(start, end),
                    _ => within,
                };
                let says = if *and {
                    Says::All(self.with_plain_tests(parts))
                } else {
                    Says::Any(parts)
                };
                (at, says)
            }
        };
        Expr {
            at,
            outer: at,
            has_parameter: holds(&self.parameters, at),
            has_name: holds(&self.columns, at),
            says,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn boxed(&self, node: &SyntaxNode, depth: usize) -> Box<Expr> {
        Box::new(self.expr(node, depth + 1))
    }

    // unproved(library): it walks `rowan` nodes
    fn each(&self, nodes: impl Iterator<Item = SyntaxNode>, depth: usize) -> Vec<Expr> {
        nodes.map(|n| self.expr(&n, depth + 1)).collect()
    }

    /// What a node without parentheses says. One function for each form that has parts,
    /// so that a level of a deep query takes little stack.
    // unproved(library): it walks a `rowan` node
    fn says(&self, node: &SyntaxNode, depth: usize) -> Says {
        match node.kind() {
            K::NULL => Says::Null,
            K::BOOLEAN => Says::Bool(self.text(node).eq_ignore_ascii_case("true")),
            K::NUMBER => Says::Number(self.text(node).to_owned()),
            K::STRING => Says::Text(crate::check::string_value(self.text(node))),
            K::QUALIFIED_INTERVAL => self.interval(node),
            K::ARRAY => self.list(node, depth),
            K::QUALIFIED_NAME => Says::Name(self.name(node)),
            K::UNARY_EXPRESSION => node
                .children()
                .next()
                .map_or(Says::Broken, |of| Says::Minus(self.boxed(&of, depth))),
            K::BINARY_EXPRESSION => self.run(node, depth),
            K::INLINE_CAST => self.cast(node, depth),
            K::FUNCTION_CALL => self.call(node, depth),
            K::AND_EXPRESSION => {
                let parts = self.each(chain(node, node.kind()).into_iter(), depth);
                Says::All(self.with_plain_tests(parts))
            }
            K::OR_EXPRESSION => Says::Any(self.each(chain(node, node.kind()).into_iter(), depth)),
            K::NOT_EXPRESSION => node.children().next().map_or(Says::Broken, |of| {
                let mut of = self.boxed(&of, depth);
                self.null_under_not(&mut of, self.is_denied(node));
                Says::Not(of)
            }),
            K::COMPARISON => self.comparison(node, depth),
            K::IN_EXPRESSION => self.within_of(node, false, depth),
            K::IS_NULL_EXPRESSION => node.children().next().map_or(Says::Broken, |of| {
                Says::IsNull(self.boxed(&of, depth), has(node, K::NOT_KW))
            }),
            K::LIKE_EXPRESSION => self.like(node, depth),
            K::MATCH_EXPRESSION => self.matching(node, depth),
            K::PARAMETER => Says::Parameter,
            K::STAR => Says::Star,
            K::MAP_EXPRESSION => Says::Options,
            _ => Says::Broken,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn interval(&self, node: &SyntaxNode) -> Says {
        let mut parts = node.children().map(|n| self.text(&n).to_owned());
        match (parts.next(), parts.next()) {
            (Some(count), Some(unit)) => Says::Interval(count, unit),
            _ => Says::Broken,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn list(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut minus = false;
        let mut items = Vec::new();
        for part in node.children_with_tokens() {
            match part.kind() {
                K::MINUS => minus = true,
                K::COMMA => minus = false,
                _ => {
                    let Some(part) = part.as_node() else { continue };
                    items.push((minus, self.expr(part, depth + 1)));
                }
            }
        }
        Says::List(items)
    }

    /// A chain of signs. What is made of it nests once for each sign, so a long chain is
    /// deep by as much.
    // unproved(library): it walks a `rowan` node
    fn run(&self, node: &SyntaxNode, depth: usize) -> Says {
        let depth = depth + node.children().count().saturating_sub(1);
        if depth > DEEPEST {
            return Says::Deep;
        }
        let mut first = None;
        let mut rest = Vec::new();
        let mut sign = Sign::Plus;
        for part in node.children_with_tokens() {
            let Some(part) = part.as_node() else {
                sign = match part.kind() {
                    K::PLUS => Sign::Plus,
                    K::MINUS => Sign::Minus,
                    K::STAR_TOKEN => Sign::Times,
                    K::SLASH => Sign::Over,
                    K::PERCENT => Sign::Modulo,
                    _ => sign,
                };
                continue;
            };
            if first.is_none() {
                first = Some(Box::new(self.expr(part, depth)));
            } else {
                rest.push((sign, self.expr(part, depth)));
            }
        }
        first.map_or(Says::Broken, |first| Says::Chain(first, rest))
    }

    // unproved(library): it walks a `rowan` node
    fn cast(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        match (parts.next(), parts.next(), parts.next()) {
            (Some(value), Some(to), None) => {
                let to = self.text(&to).trim_matches('`').to_ascii_lowercase();
                Says::Cast(self.boxed(&value, depth + CALL - 1), to)
            }
            _ => Says::Broken,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn call(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        let Some(first) = parts.next() else {
            return Says::Broken;
        };
        let written = self.text(&first).to_ascii_lowercase();
        let (name, kind) = match Catalog::cached().function(&written) {
            Some(row) if row.kind == "agg" => (row.name.clone(), Kind::Aggregate),
            Some(row) => (row.name.clone(), Kind::Scalar),
            None => (written.clone(), Kind::Unknown),
        };
        Says::Call(Call {
            name,
            kind,
            is_quoted: written.starts_with('`'),
            args: self.each(parts, depth + CALL - 1),
        })
    }

    // unproved(library): it walks a `rowan` node
    fn comparison(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        match (parts.next(), parts.next(), parts.next()) {
            (Some(left), Some(right), None) => {
                let op = compares(node);
                let (mut left, mut right) = (self.boxed(&left, depth), self.boxed(&right, depth));
                // `a == false` and `a != true` are `NOT a` to the engine
                // (`BooleanFunctionEqualsElimination.java`).
                let denies = Says::Bool(op == Compare::Ne);
                if matches!(op, Compare::Eq | Compare::Ne) {
                    let is_denied = self.is_denied(node);
                    if right.says == denies {
                        self.null_under_not(&mut left, is_denied);
                    } else if left.says == denies {
                        self.null_under_not(&mut right, is_denied);
                    }
                }
                Says::Compare(op, left, right)
            }
            _ => Says::Broken,
        }
    }

    /// Whether what stands around a node denies it: an odd number of `NOT`s and `== false`.
    /// The engine takes two of them away before it makes one of the sides of an `OR`.
    // unproved(library): it walks a `rowan` node
    fn is_denied(&self, node: &SyntaxNode) -> bool {
        let (mut is_denied, mut of) = (false, node.clone());
        while let Some(around) = of.parent() {
            match around.kind() {
                K::PARENTHESIZED_EXPRESSION => {}
                K::NOT_EXPRESSION => is_denied = !is_denied,
                K::COMPARISON => {
                    let mut others = around.children().filter(|side| *side != of);
                    let value = others.next().map(|side| bare(&side));
                    let Some(value) = value.filter(|side| side.kind() == K::BOOLEAN) else {
                        break;
                    };
                    let is_true = self.text(&value).eq_ignore_ascii_case("true");
                    match compares(&around) {
                        Compare::Eq => is_denied ^= !is_true,
                        Compare::Ne => is_denied ^= is_true,
                        _ => break,
                    }
                }
                _ => break,
            }
            of = around;
        }
        is_denied
    }

    /// What a `NOT` makes null whatever the row is: `n IN (1, null)`, and `n IN (1, null) OR n
    /// == 2`, which is one `IN` to the engine (`CombineDisjunctions.java`). Measured on 9.5.6.
    // unproved(library): it compares tokens of the query
    fn null_under_not(&self, of: &mut Expr, is_denied: bool) {
        match &mut of.says {
            Says::In(value, false, values) => null_beside_null(value, values),
            Says::All(parts) if parts.len() > 1 => {
                let one = self.words(parts.first().map_or(of.at, |part| part.at));
                let is_one = parts.iter().all(|part| self.words(part.at) == one);
                let lists_null = |part: &Expr| match &part.says {
                    Says::In(_, false, values) => values.iter().any(|value| is_null(value, 0)),
                    _ => false,
                };
                if is_one && parts.iter().all(lists_null) {
                    self.dropped.borrow_mut().push(of.at);
                    *of = made(of.at, Says::Null);
                }
            }
            Says::Any(parts) if !is_denied => {
                let mut has_null = false;
                let things = parts.iter().map(|part| match &part.says {
                    Says::In(of, false, values) if values.iter().all(|of| !of.has_name) => {
                        has_null |= values.iter().any(|value| is_null(value, 0));
                        Some(self.words(of.at))
                    }
                    Says::Compare(Compare::Eq, left, right) => {
                        match (left.has_name, right.has_name) {
                            (true, false) => Some(self.words(left.at)),
                            (false, true) => Some(self.words(right.at)),
                            _ => None,
                        }
                    }
                    _ => None,
                });
                let things: Option<Vec<&[Word<'_>]>> = things.collect();
                let is_one = things.is_some_and(|of| of.windows(2).all(|two| two[0] == two[1]));
                if is_one && has_null {
                    self.dropped.borrow_mut().push(of.at);
                    *of = made(of.at, Says::Null);
                }
            }
            _ => {}
        }
    }

    // unproved(library): it walks a `rowan` node
    fn within_of(&self, node: &SyntaxNode, is_denied: bool, depth: usize) -> Says {
        let mut parts = node.children();
        let Some(left) = parts.next() else {
            return Says::Broken;
        };
        let is_not = has(node, K::NOT_KW) != is_denied;
        let rest: Vec<SyntaxNode> = parts.collect();
        if left.kind() == K::IN_TUPLE || rest.iter().any(|n| n.kind() == K::IN_TUPLE) {
            return Says::InTuples(self.each(left.children(), depth), is_not);
        }
        match rest.first().filter(|n| n.kind() == K::SOURCE_SUBQUERY) {
            Some(sub) => {
                let was_where = self.is_where.replace(false);
                let mut of = self.pipeline(sub, depth + IN_QUERY);
                self.is_where.set(was_where);
                if !self.is_ordered {
                    newest_first(&mut of);
                }
                let value = self.boxed(&left, depth + IN_QUERY - 1);
                Says::InQuery(value, is_not, Box::new(of))
            }
            None => {
                let mut of = self.boxed(&left, depth);
                let values = self.each(rest.into_iter(), depth);
                if is_not {
                    null_beside_null(&mut of, &values);
                }
                Says::In(of, is_not, values)
            }
        }
    }

    // unproved(library): it walks a `rowan` node
    fn like(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        let Some(of) = parts.next() else {
            return Says::Broken;
        };
        Says::Like(Like {
            of: self.boxed(&of, depth + MATCH - 1),
            is_not: has(node, K::NOT_KW),
            is_regex: has(node, K::RLIKE_KW),
            patterns: self.each(parts, depth),
        })
    }

    // unproved(library): it walks a `rowan` node
    fn matching(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        match (parts.next(), parts.next(), parts.next()) {
            (Some(field), Some(query), None) => {
                let depth = depth + MATCH - 1;
                Says::Match(self.boxed(&field, depth), self.boxed(&query, depth))
            }
            _ => Says::Broken,
        }
    }
}

/// Whether a box of a command takes a part of it as a value: a name, a call, a text or
/// what parentheses hold, and not the name the command gives its answer.
// unproved(library): it walks `rowan` nodes
fn is_value(command: &SyntaxNode, part: &SyntaxNode) -> bool {
    matches!(
        part.kind(),
        K::QUALIFIED_NAME | K::FUNCTION_CALL | K::PARENTHESIZED_EXPRESSION | K::STRING
    ) && !(has(command, K::EQ) && command.children().next().as_ref() == Some(part))
}

/// The value of a field that has none, which no query that parses has.
fn broken(at: ByteSpan) -> Expr {
    Expr {
        at,
        outer: at,
        has_parameter: false,
        has_name: false,
        says: Says::Broken,
    }
}
