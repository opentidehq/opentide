//! What a query says, as plain data, for the lowering to the detection MIR
//! (`opentide-lower`): no parentheses, one list for a chain of one connective, and each
//! name, text and pattern read once. [`read`] makes it of the parser's tree.
//!
//! It says how a query is written, and of the catalogue only which function a call names.
//! The type of a part, the value of a constant and the column that a name stands for are
//! not in it: whoever reads the data finds them.
//!
//! Verus: out of scope (rule 4): [`read`] walks `rowan` trees. The types are plain data

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::syntax::SyntaxKind as K;
use crate::{Catalog, SyntaxNode, parser};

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
    /// The `*` that a call is given.
    Star,
    /// `{"a": 1}`, which a call is given.
    Options,
    /// An expression that is in more than [`DEEPEST`] others and pipelines.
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
    };
    let mut names = Vec::new();
    let mut is_limited = false;
    for node in query.descendants() {
        let start = at(&node).start;
        match node.kind() {
            K::PARAMETER => reader.parameters.push(start),
            K::QUALIFIED_NAME => reader.columns.push(start),
            K::LIMIT_COMMAND => is_limited |= !has(&node, K::BY_KW),
            _ => {}
        }
        if matches!(node.kind(), K::QUALIFIED_NAME | K::NAME_PATTERN)
            && let Some(name) = reader.name(&node)
        {
            reader.named.push(start);
            names.push(name);
        }
    }
    let main = reader.pipeline(&query, 0);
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
    }))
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
                Some(condition) => Does::Where(self.expr(&condition, depth)),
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
            K::STATS_COMMAND | K::INLINE_STATS_COMMAND => Does::Stats(Stats {
                is_inline: command.kind() == K::INLINE_STATS_COMMAND,
                gives: self.fields(command, false, depth),
                by: self.fields(command, true, depth),
            }),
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

    /// A field of `ROW`, `EVAL`, `STATS` or `BY`: its name, value and condition.
    // unproved(library): it walks a `rowan` node
    fn field(&self, field: &SyntaxNode, depth: usize) -> Field {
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
        Field {
            at: at(field),
            name,
            value: value.map_or_else(|| broken(at(field)), |n| self.expr(&n, depth)),
            only: only.map(|n| self.expr(&n, depth)),
        }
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
        let sets = match kind {
            Command::Dissect => {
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
            Command::Enrich => {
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
        };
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

    /// An expression that is in `depth` expressions and pipelines.
    // unproved(library): it walks a `rowan` node
    fn expr(&self, node: &SyntaxNode, depth: usize) -> Expr {
        let outer = at(node);
        let node = bare(node);
        let at = at(&node);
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
            K::AND_EXPRESSION => Says::All(self.each(chain(node, node.kind()).into_iter(), depth)),
            K::OR_EXPRESSION => Says::Any(self.each(chain(node, node.kind()).into_iter(), depth)),
            K::NOT_EXPRESSION => node
                .children()
                .next()
                .map_or(Says::Broken, |of| Says::Not(self.boxed(&of, depth))),
            K::COMPARISON => self.comparison(node, depth),
            K::IN_EXPRESSION => self.within_of(node, depth),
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
            (Some(left), Some(right), None) => Says::Compare(
                compares(node),
                self.boxed(&left, depth),
                self.boxed(&right, depth),
            ),
            _ => Says::Broken,
        }
    }

    // unproved(library): it walks a `rowan` node
    fn within_of(&self, node: &SyntaxNode, depth: usize) -> Says {
        let mut parts = node.children();
        let Some(left) = parts.next() else {
            return Says::Broken;
        };
        let is_not = has(node, K::NOT_KW);
        let rest: Vec<SyntaxNode> = parts.collect();
        if left.kind() == K::IN_TUPLE || rest.iter().any(|n| n.kind() == K::IN_TUPLE) {
            return Says::InTuples(self.each(left.children(), depth), is_not);
        }
        match rest.first().filter(|n| n.kind() == K::SOURCE_SUBQUERY) {
            Some(sub) => Says::InQuery(
                self.boxed(&left, depth + IN_QUERY - 1),
                is_not,
                Box::new(self.pipeline(sub, depth + IN_QUERY)),
            ),
            None => Says::In(
                self.boxed(&left, depth),
                is_not,
                self.each(rest.into_iter(), depth),
            ),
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
