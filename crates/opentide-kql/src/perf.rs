//! Warnings for public slow KQL shapes.
//!
//! Source: <https://learn.microsoft.com/en-us/kusto/query/best-practices>
//!
//! Join cardinality and `hint.shufflekey` are intentionally absent: the engine
//! cannot know which side is larger.

use crate::ast;
use crate::schema::{self, Analysis, Known};
use crate::syntax::SyntaxNode;
use foldhash::{HashMap, HashMapExt, HashSet, HashSetExt};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes};
use opentide_parse::ast::AstNode;

const CITE: &str = "https://learn.microsoft.com/en-us/kusto/query/best-practices";

/// Where a [`Pipeline`] is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Place {
    /// A tabular expression, with its own source.
    Query,
    /// The subquery of a `fork`, `partition`, `mv-apply` or `facet`.
    Subquery {
        /// The operator is the first of its pipeline, so the rows are the
        /// source's own, which no operator filtered or reshaped before.
        of_source: bool,
    },
}

impl Place {
    /// The pipeline's rows are a source's own.
    pub(crate) fn of_source(self) -> bool {
        matches!(self, Place::Query | Place::Subquery { of_source: true })
    }
}

/// One tabular expression, or a subquery, as the checks read it: its span,
/// and its operators (the legacy node name of each, and its span).
pub(crate) struct Pipeline {
    pub(crate) span: ByteSpan,
    pub(crate) place: Place,
    pub(crate) ops: Vec<Op>,
    /// The first filter, where operators come before it.
    pub(crate) late: Option<Late>,
}

/// A filter that comes after other operators.
pub(crate) struct Late {
    pub(crate) reads: Reads,
    /// What each operator before it lets pass, in order.
    pub(crate) passes: Vec<Passes>,
}

/// An operator of a [`Pipeline`].
pub(crate) struct Op {
    pub(crate) kind: &'static str,
    pub(crate) span: ByteSpan,
    /// It calls a function of the rows' order ([`reads_row_order`]).
    pub(crate) ordered: bool,
}

/// The filters after an operator that keep the same rows when they move ahead
/// of it.
pub(crate) enum Passes {
    /// Every one: the operator only orders the rows, or drops rows or columns.
    Any,
    /// One that reads no column the operator makes. The operator works on
    /// each row alone.
    Makes(Made),
    /// One that reads these columns alone. The operator makes a row of a
    /// group, or picks one, and each of these is one value for the whole
    /// group: `summarize arg_max(TimeGenerated, *) by Id | where Status ==
    /// 'open'` asks whether the last row is open, and with the filter first,
    /// for the last open row (#4891).
    Keys(Vec<String>),
    /// None: the operator picks rows by their place or their number (`top 1
    /// by TimeGenerated | where EventID == 4625`: the last event is a
    /// failure), brings in rows of its own (`union`), or nothing here says
    /// what it does with the rows.
    Nothing,
}

/// The columns an operator adds to its rows.
#[derive(Default)]
pub(crate) struct Made {
    /// The names it gives, or may give.
    names: HashSet<String>,
    /// It may add others, that its text does not name (a `join`'s right side,
    /// the name Kusto gives `extend tostring(EventID)`): a filter passes only
    /// on columns the pass knows the operator is given.
    others: bool,
}

impl Made {
    /// Whatever `node` names, in an operator whose columns are not read one
    /// by one.
    fn any_of(node: &SyntaxNode, others: bool) -> Self {
        Self {
            names: names_in(node).collect(),
            others,
        }
    }

    /// The columns of `extend`, `project`, `serialize` or `mv-expand` items.
    /// `a = f(b)` makes `a`. A bare name is the column it was, or, where
    /// `rewrites`, a new one. Kusto names what `f(b)` makes.
    fn of_items(items: impl Iterator<Item = ast::ColumnItem>, rewrites: bool) -> Self {
        let mut made = Self::default();
        for item in items {
            match &item {
                ast::ColumnItem::Assignment(set) => {
                    made.names
                        .extend(set.name().and_then(|name| column_name(name.syntax())));
                }
                ast::ColumnItem::TupleAssignment(set) => {
                    if let Some(tuple) = set.name_tuple() {
                        made.names.extend(names_in(tuple.syntax()));
                    }
                }
                ast::ColumnItem::Expr(value) => match column_name(value.syntax()) {
                    Some(name) if rewrites => {
                        made.names.insert(name);
                    }
                    Some(_) => {}
                    None => {
                        made.names.extend(names_in(value.syntax()));
                        made.others = true;
                    }
                },
            }
        }
        made
    }
}

/// What a filter reads.
pub(crate) struct Reads {
    /// Each name in it, a column's or a `let`'s, and one that
    /// `column_ifexists` is given.
    names: HashSet<String>,
    /// It reads every column (`* has 'x'`, `pack_all()`), or one it finds the
    /// name of.
    whole: bool,
}

impl Reads {
    pub(crate) fn of(filter: &SyntaxNode) -> Self {
        use crate::syntax::SyntaxKind as K;
        let mut names: HashSet<String> = names_in(filter).collect();
        let mut whole = false;
        for node in filter.descendants() {
            match node.kind() {
                K::STAR_EXPR | K::STAR_ARG => whole = true,
                K::FUNCTION_CALL => {
                    let Some(call) = ast::FunctionCall::cast(node) else {
                        continue;
                    };
                    match call.name().as_ref().map(|name| name.text()) {
                        Some("pack_all") => whole = true,
                        Some("column_ifexists" | "columnifexists") => {
                            let name = call.arguments().next().and_then(|argument| {
                                argument
                                    .syntax()
                                    .descendants()
                                    .find(|n| n.kind() == K::LITERAL)
                                    .and_then(|n| crate::syntax_util::string_value(&n))
                            });
                            whole |= name.is_none();
                            names.extend(name);
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        Self { names, whole }
    }
}

/// The names in `node`: not a function's, nor a member's after a dot.
fn names_in(node: &SyntaxNode) -> impl Iterator<Item = String> {
    node.descendants()
        .filter(|n| n.kind() == crate::syntax::SyntaxKind::NAME_REF)
        .filter_map(|n| column_name(&n))
}

impl Passes {
    /// What `op` lets pass.
    pub(crate) fn of(op: &ast::TabularOperator) -> Self {
        use ast::TabularOperator as O;
        match op {
            O::WhereOperator(_)
            | O::FilterOperator(_)
            | O::ProjectAwayOperator(_)
            | O::ProjectKeepOperator(_)
            | O::ProjectReorderOperator(_)
            | O::SortOperator(_)
            | O::SearchOperator(_) => Self::Any,
            O::ProjectOperator(op) => Self::Makes(Made::of_items(op.column_items(), false)),
            O::ExtendOperator(op) => Self::Makes(Made::of_items(op.column_items(), false)),
            O::SerializeOperator(op) => Self::Makes(Made::of_items(op.column_items(), false)),
            O::DistinctOperator(op) => Self::Makes(Made::of_items(op.column_items(), false)),
            O::MvExpandOperator(op) => {
                let mut made = Made::of_items(
                    op.mv_expand_items().filter_map(|item| item.column_item()),
                    true,
                );
                // `with_itemindex = i`.
                made.names.extend(op.mv_options().filter_map(|option| {
                    let value = option.value()?.syntax().text().to_string();
                    Some(value.trim().to_owned())
                }));
                Self::Makes(made)
            }
            // `parse` and `parse-kv` declare each column they make with its
            // type, which is no name of an expression.
            O::ProjectRenameOperator(_)
            | O::ParseOperator(_)
            | O::ParseWhereOperator(_)
            | O::ParseKvOperator(_) => {
                let mut made = Made::any_of(op.syntax(), false);
                made.names.extend(
                    op.syntax()
                        .descendants_with_tokens()
                        .filter_map(rowan::NodeOrToken::into_token)
                        .filter(|token| {
                            !matches!(
                                token.kind(),
                                crate::syntax::SyntaxKind::WHITESPACE
                                    | crate::syntax::SyntaxKind::COMMENT
                            )
                        })
                        .map(|token| schema::unquote_name(token.text()).to_owned()),
                );
                Self::Makes(made)
            }
            // Its subquery runs once for each row, over what the row holds.
            O::MvApplyOperator(_) => Self::Makes(Made::any_of(op.syntax(), true)),
            // `kind` is `leftouter` or `inner`. A column both sides have is
            // the left one's.
            O::LookupOperator(_) => Self::Makes(Made {
                others: true,
                ..Made::default()
            }),
            O::SummarizeOperator(summarize) => Self::Keys(plain_keys(
                summarize.by_token().as_ref(),
                summarize.column_items(),
            )),
            O::JoinOperator(join) => Self::of_join(join),
            // `make-series` too: without `from` and `to` its series start and
            // end where the rows it is given do.
            _ => Self::Nothing,
        }
    }

    /// A `join` passes a filter on its left rows where the kind neither picks
    /// among them nor gives a row that has none.
    fn of_join(join: &ast::JoinOperator) -> Self {
        let kind = join
            .operator_options()
            .find(|option| {
                option
                    .name()
                    .is_some_and(|name| name.text().eq_ignore_ascii_case("kind"))
            })
            .and_then(|option| option.value())
            .map(|value| {
                value
                    .syntax()
                    .text()
                    .to_string()
                    .trim()
                    .to_ascii_lowercase()
            });
        match kind.as_deref() {
            // The left rows, and no column of the right side.
            Some("leftsemi" | "leftanti" | "leftantisemi" | "anti") => Self::Any,
            // A column both sides have is the left one's; the right one's
            // gets a new name.
            Some("inner" | "leftouter") => Self::Makes(Made {
                others: true,
                ..Made::default()
            }),
            // One left row for each value of the keys.
            // With a `where` in place of the `on`, no key is known (#5200).
            None | Some("innerunique") if !crate::syntax_util::joins_where(join) => Self::Keys(
                join.exprs()
                    .filter_map(|on| left_key(on.syntax()))
                    .collect(),
            ),
            _ => Self::Nothing,
        }
    }

    /// Whether a filter that reads `filter` may move ahead of the operator,
    /// which is given the columns of `input`.
    fn lets<'a>(&self, filter: &Reads, input: impl FnOnce() -> Option<&'a schema::Schema>) -> bool {
        match self {
            Self::Any => true,
            Self::Makes(made) => {
                filter.names.is_disjoint(&made.names)
                    && (!made.others
                        || input().is_some_and(|input| {
                            filter.names.iter().all(|name| input.column(name).is_some())
                        }))
            }
            Self::Keys(keys) => {
                !filter.names.is_empty() && filter.names.iter().all(|name| keys.contains(name))
            }
            Self::Nothing => false,
        }
    }
}

/// The columns the items after `by` name and nothing more: `by Account,
/// bin(TimeGenerated, 1h), Host = Computer` has the one, `Account`.
fn plain_keys(
    by: Option<&crate::syntax::SyntaxToken>,
    items: impl Iterator<Item = ast::ColumnItem>,
) -> Vec<String> {
    let Some(by) = by.map(|token| token.text_range().end()) else {
        return Vec::new();
    };
    items
        .filter(|item| item.syntax().text_range().start() >= by)
        .filter_map(|item| column_name(item.syntax()))
        .collect()
}

/// The left column a `join`'s condition matches by its value: `Account`, or
/// `$left.Account == $right.Name` in either order. `None` for another
/// condition.
fn left_key(on: &SyntaxNode) -> Option<String> {
    column_name(on).or_else(|| {
        let text = on.text().to_string();
        let (one, other) = text.split_once("==")?;
        [one, other]
            .into_iter()
            .find_map(|side| side.trim().strip_prefix("$left."))
            .filter(|name| name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .map(str::to_owned)
    })
}

/// The column an expression is, when it is a bare name.
fn column_name(node: &SyntaxNode) -> Option<String> {
    let name = crate::syntax_util::simple_ident(node)?.text().to_string();
    Some(schema::unquote_name(name.trim()).to_owned())
}

/// The function reads the rows before or after its own, so a filter that calls
/// it needs the order an operator before it made, and all of its rows.
pub(crate) fn reads_row_order(function: &str) -> bool {
    matches!(
        function,
        "prev"
            | "next"
            | "row_number"
            | "row_cumsum"
            | "row_rank_dense"
            | "row_rank_min"
            | "row_window_session"
    )
}

/// The checks over the pipelines of a query, in source order.
pub(crate) fn check(
    pipelines: &[Pipeline],
    lines: &LineIndex<'_>,
    columns: &Analysis,
    out: &mut Vec<Diagnostic>,
) {
    let columns = Columns::new(columns);
    for pipeline in pipelines {
        warn_pipeline(pipeline, lines, &columns, out);
    }
}

/// The column pass's analysis, with its pipelines indexed by span:
/// [`Analysis::pipeline`] is a scan of every pipeline, and the checks look
/// one up per pipeline, so a query of thousands of `let` functions spent
/// most of its analysis here (#1424).
struct Columns<'a> {
    analysis: &'a Analysis,
    by_span: HashMap<ByteSpan, &'a schema::Pipeline>,
}

impl<'a> Columns<'a> {
    fn new(analysis: &'a Analysis) -> Self {
        let mut by_span = HashMap::with_capacity(analysis.pipelines.len());
        for pipeline in &analysis.pipelines {
            // The first of a span, as `Analysis::pipeline` finds it.
            by_span.entry(pipeline.span).or_insert(pipeline);
        }
        Columns { analysis, by_span }
    }

    fn pipeline(&self, span: ByteSpan) -> Option<&'a schema::Pipeline> {
        self.by_span.get(&span).copied()
    }

    /// The columns the operator at `op`, of the pipeline at `span`, is given.
    fn input(&self, span: ByteSpan, op: ByteSpan) -> Option<&'a schema::Schema> {
        let stages = &self.pipeline(span)?.stages;
        stages
            .iter()
            .find(|stage| stage.span == op)
            .map(|stage| &stage.input)
    }

    fn reads(&self, span: ByteSpan) -> impl Iterator<Item = &'a schema::Reference> {
        self.analysis.reads(span)
    }
}

/// The checks over the tokens of a query (`search`, `union *`, a wildcard
/// table): a token scan that reads no tree's shape, so it runs on broken
/// input too. The tokens are the tree's, gathered by the analysis's one walk
/// ([`ScopeTokens::see`]): the lexer's, read once (#2915).
pub(crate) fn check_scope(tokens: &ScopeTokens, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    warn_scope(&tokens.0, lines, out);
}

/// The tokens the scope checks read, gathered as the analysis's walk meets
/// them.
#[derive(Default)]
pub(crate) struct ScopeTokens(Vec<Tok>);

impl ScopeTokens {
    /// Takes in one token of the tree, in order.
    pub(crate) fn see(&mut self, token: &crate::syntax::SyntaxToken) {
        let range = token.text_range();
        let (start, end) = (usize::from(range.start()), usize::from(range.end()));
        if let Some(mut tok) = scope_token(token.kind(), start, end, token.text()) {
            tok.tabular = starts_tabular(token);
            self.0.push(tok);
        }
    }
}

/// Whether `token` is the `search` or `union` that starts a tabular
/// expression, wherever that is: a `let`, a `join`'s or a `union`'s
/// parentheses, a function's body (#4690). A `search` after a pipe reads the
/// rows before it, and a column may have either name.
fn starts_tabular(token: &crate::syntax::SyntaxToken) -> bool {
    use crate::syntax::SyntaxKind as K;
    let node = match token.kind() {
        K::SEARCH_KW => K::SEARCH_SOURCE,
        K::UNION_KW => K::UNION_OPERATOR,
        _ => return false,
    };
    token.parent().is_some_and(|parent| parent.kind() == node)
}

/// The pipeline starts from a table (or ASIM parser), not a `let`.
fn source_is_table(expr: ByteSpan, columns: &Columns<'_>) -> bool {
    columns.pipeline(expr).is_some_and(|p| p.reads_dataset())
}

/// The filter reads a column an operator before it makes, so it cannot move
/// ahead of that operator (#109): one an `extend` (or `summarize`, `parse`,
/// ...) made, or one the source does not have, which a `join`, `lookup` or
/// `union` brought in.
fn reads_made_column(filter: ByteSpan, expr: ByteSpan, columns: &Columns<'_>) -> bool {
    let source = columns
        .pipeline(expr)
        .map(|p| &p.source)
        .filter(|s| s.known != Known::Open);
    columns.reads(filter).any(|r| {
        let made = r
            .column
            .as_ref()
            .and_then(|c| c.made_by)
            // A column an operator around a subquery made is there from the
            // subquery's first operator on.
            .is_some_and(|made| expr.start <= made.span.start && made.span.end <= filter.start);
        made || source.is_some_and(|s| s.column(&r.name).is_none())
    })
}

pub(crate) fn is_filter(kind: &str) -> bool {
    matches!(kind, "where_operator" | "filter_operator")
}

fn is_narrowing_project(kind: &str) -> bool {
    matches!(
        kind,
        "project_operator" | "project_keep_operator" | "project_away_operator"
    )
}

/// The operator leaves only the columns it names or makes: a `join` after it
/// is already narrow (#109).
fn narrows(kind: &str) -> bool {
    is_narrowing_project(kind)
        || matches!(
            kind,
            "summarize_operator" | "distinct_operator" | "count_operator" | "make_series_operator"
        )
}

fn warn_pipeline(
    pipeline: &Pipeline,
    lines: &LineIndex,
    columns: &Columns<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let ops = &pipeline.ops;
    let expr = pipeline.span;
    if pipeline.place.of_source()
        && source_is_table(expr, columns)
        && let Some(at) = ops.iter().position(|op| is_filter(op.kind))
        && let (before @ [_, ..], late) = (&ops[..at], &ops[at])
        && let Some(Late { reads, passes }) = &pipeline.late
        && !reads.whole
        // Past an operator that reads the rows' order (`extend n =
        // row_number()`), a filter would change what it gives.
        && !late.ordered
        && before
            .iter()
            .zip(passes)
            .all(|(op, passes)| !op.ordered && passes.lets(reads, || columns.input(expr, op.span)))
        && !reads_made_column(late.span, expr, columns)
    {
        let keyword = if late.kind == "filter_operator" {
            "filter"
        } else {
            "where"
        };
        let place = match pipeline.place {
            Place::Query => "after the table reference",
            Place::Subquery { .. } => "of its subquery",
        };
        push(
            out,
            lines,
            codes::KQL_WHERE_NOT_FIRST,
            format!(
                "`{keyword}` is not the first operator {place}; filter before later operators ({CITE})"
            ),
            late.span.start,
            late.span.end,
        );
    }

    // Warn only when a `join` runs on wide columns and a later `project`
    // shows the reversed order. A project, summarize or distinct already
    // before the join, or no project at all, is not this diagnostic. A `let`
    // (or a `union` of them) that ends in one of those is narrow already.
    // `summarize` itself is never warned: it already returns only the
    // columns it names, and projecting before `arg_max(T, *)` would change
    // its result (#109).
    let mut narrowed = columns.pipeline(expr).is_some_and(|p| p.source.narrowed);
    for (index, op) in ops.iter().enumerate() {
        if narrows(op.kind) {
            narrowed = true;
            continue;
        }
        if narrowed || op.kind != "join_operator" {
            continue;
        }
        let project_later = ops
            .iter()
            .skip(index + 1)
            .any(|later| is_narrowing_project(later.kind));
        if !project_later {
            continue;
        }
        push(
            out,
            lines,
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT,
            format!(
                "`join` runs before `project` narrows columns; project the needed columns first ({CITE})"
            ),
            op.span.start,
            op.span.end,
        );
    }
}

#[derive(Debug)]
enum Kind {
    Word(String),
    Star,
    Pipe,
    LParen,
    RParen,
    Semi,
    String,
    /// A number (`2`, `1.5`, `10m`): a scalar, never a table (`2 * 3`).
    Number,
    /// `}`: the end of a function's body, and of the statement in it.
    RBrace,
    /// Any other token (an operator, a bracket, a character no token takes):
    /// it takes the place it stands in, so a `*` after it is no table.
    Other,
}

struct Tok {
    start: usize,
    end: usize,
    kind: Kind,
    /// [`starts_tabular`]. The checks also take a `search` or `union` that
    /// starts a statement by its tokens alone: a query too broken for its
    /// tree to say so still gets them.
    tabular: bool,
}

/// The scope checks' reading of one of the lexer's tokens, of `kind` over
/// `start..end` holding `text`: trivia is none, a quoted name counts as a
/// string, as its quotes did, a word is any token that starts with a letter
/// or `_` and any name that starts with a digit (names, keywords, word operators, a hyphen keyword whole), and any
/// other token keeps its place (`Other`), so a string, a verbatim string, a
/// comment and a fence end where the lexer ends them (#2915).
fn scope_token(
    kind: crate::syntax::SyntaxKind,
    start: usize,
    end: usize,
    text: &str,
) -> Option<Tok> {
    use crate::syntax::SyntaxKind as K;
    let kind = match kind {
        K::WHITESPACE | K::COMMENT => return None,
        K::STRING | K::QUOTED_IDENT => Kind::String,
        K::NUMBER | K::TIMESPAN => Kind::Number,
        K::STAR => Kind::Star,
        K::PIPE => Kind::Pipe,
        K::L_PAREN => Kind::LParen,
        K::R_PAREN => Kind::RParen,
        K::SEMICOLON => Kind::Semi,
        K::R_BRACE => Kind::RBrace,
        _ if kind == K::IDENT
            || text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') =>
        {
            Kind::Word(text.to_string())
        }
        _ => Kind::Other,
    };
    Some(Tok {
        start,
        end,
        kind,
        tabular: false,
    })
}

/// The tokens of `source` the scope checks read, for a rule's checks. The
/// parse is the one the analysis of the same text made (`parse_once`).
fn tokenize(source: &str) -> Vec<Tok> {
    let root = crate::syntax::SyntaxNode::new_root(crate::parser::parse_once(source).green);
    let mut tokens = ScopeTokens::default();
    for element in root.descendants_with_tokens() {
        if let rowan::NodeOrToken::Token(token) = element {
            tokens.see(&token);
        }
    }
    tokens.0
}

enum SearchShape {
    Unscoped,
    Scoped,
    Wildcard(Vec<(usize, usize)>),
}

fn warn_scope(tokens: &[Tok], lines: &LineIndex, out: &mut Vec<Diagnostic>) {
    // The findings already made, by code and start: a query can hold as many
    // as it has tokens, so a search of `out` for each would be quadratic.
    let mut seen: HashSet<(&'static str, usize)> = HashSet::new();
    let mut push = |out: &mut Vec<Diagnostic>, code: &'static str, message, start, end| {
        if seen.insert((code, start)) {
            let range = lines.range(ByteSpan::new(start, end));
            out.push(Diagnostic::warning(code, message, range));
        }
    };
    let mut depth = 0i32;
    let mut at_source = true;
    let mut after_pipe = false;
    for (i, tok) in tokens.iter().enumerate() {
        match &tok.kind {
            Kind::LParen => {
                depth += 1;
            }
            Kind::RParen => {
                depth = (depth - 1).max(0);
                after_pipe = false;
            }
            Kind::Semi if depth == 0 => {
                at_source = true;
                after_pipe = false;
            }
            Kind::Pipe => {
                after_pipe = true;
                at_source = false;
            }
            Kind::Star if at_source => {
                push(
                    out,
                    codes::KQL_WILDCARD_TABLE,
                    format!(
                        "wildcard table `*` scans every table; name the table instead ({CITE})"
                    ),
                    tok.start,
                    tok.end,
                );
                at_source = false;
                after_pipe = false;
            }
            Kind::Word(word) if word == "search" && (at_source || tok.tabular) => {
                match classify_search(tokens, i) {
                    SearchShape::Unscoped => push(
                        out,
                        codes::KQL_UNSCOPED_SEARCH,
                        format!(
                            "unscoped `search` reads every table; scope it with `in (Table, ...)` or start from a table ({CITE})"
                        ),
                        tok.start,
                        tok.end,
                    ),
                    SearchShape::Wildcard(stars) => {
                        for (start, end) in stars {
                            push(
                                out,
                                codes::KQL_WILDCARD_TABLE,
                                format!(
                                    "wildcard table `*` scans every table; name the table instead ({CITE})"
                                ),
                                start,
                                end,
                            );
                        }
                    }
                    SearchShape::Scoped => {}
                }
                at_source = false;
                after_pipe = false;
            }
            Kind::Word(word) if word == "union" && (at_source || after_pipe || tok.tabular) => {
                if let Some((start, end)) = union_star(tokens, i) {
                    push(
                        out,
                        codes::KQL_UNSCOPED_UNION,
                        format!(
                            "unscoped `union` uses wildcard table `*` and reads every table; name the tables instead ({CITE})"
                        ),
                        start,
                        end,
                    );
                }
                at_source = false;
                after_pipe = false;
            }
            Kind::Word(_)
            | Kind::String
            | Kind::Star
            | Kind::Number
            | Kind::RBrace
            | Kind::Other => {
                if at_source {
                    at_source = false;
                }
                after_pipe = false;
            }
            Kind::Semi => {}
        }
    }
}

/// `search *` and `union *` in a Sentinel rule ([`crate::rule_findings`]):
/// errors at the same places the scope warnings take, the `search` keyword
/// and the `*` of the union.
pub(crate) fn rule_scope(source: &str, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    // Most rules hold neither word: their tree is not walked again.
    if !source.contains('*') || !(source.contains("search") || source.contains("union")) {
        return;
    }
    let tokens = tokenize(source);
    let mut depth = 0i32;
    let mut at_source = true;
    let mut after_pipe = false;
    for (i, tok) in tokens.iter().enumerate() {
        match &tok.kind {
            Kind::LParen => depth += 1,
            Kind::RParen => {
                depth = (depth - 1).max(0);
                after_pipe = false;
            }
            Kind::Semi if depth == 0 => {
                at_source = true;
                after_pipe = false;
            }
            Kind::Pipe => {
                after_pipe = true;
                at_source = false;
            }
            Kind::Word(word) if word == "search" && (at_source || tok.tabular) => {
                if search_star(&tokens, i) {
                    out.push(Diagnostic::error(
                        codes::KQL_RULE_SEARCH_STAR,
                        "`search *` reads every table: a Microsoft Sentinel analytics rule's \
                         query cannot contain it; start from the tables the rule needs",
                        lines.range(ByteSpan::new(tok.start, tok.end)),
                    ));
                }
                at_source = false;
                after_pipe = false;
            }
            Kind::Word(word) if word == "union" && (at_source || after_pipe || tok.tabular) => {
                if let Some((start, end)) = union_star(&tokens, i) {
                    out.push(Diagnostic::error(
                        codes::KQL_RULE_UNION_STAR,
                        "`union *` reads every table: a Microsoft Sentinel analytics rule's \
                         query cannot contain it; name the tables instead",
                        lines.range(ByteSpan::new(start, end)),
                    ));
                }
                at_source = false;
                after_pipe = false;
            }
            Kind::Word(_)
            | Kind::String
            | Kind::Star
            | Kind::Number
            | Kind::RBrace
            | Kind::Other => {
                at_source = false;
                after_pipe = false;
            }
            Kind::Semi => {}
        }
    }
}

/// The `search` at `index` has no `in (...)` list and a bare `*` among its
/// top-level arguments: `search *`, `search kind=case_sensitive *`.
fn search_star(tokens: &[Tok], index: usize) -> bool {
    let mut depth = 0i32;
    let mut star = false;
    for (offset, tok) in tokens.iter().enumerate().skip(index + 1) {
        match &tok.kind {
            Kind::Pipe | Kind::Semi | Kind::RBrace if depth == 0 => break,
            Kind::RParen if depth == 0 => break,
            Kind::LParen => depth += 1,
            Kind::RParen => depth -= 1,
            Kind::Word(word) if depth == 0 && word == "in" => return false,
            Kind::Star if depth == 0 && bare(tokens, offset) => star = true,
            _ => {}
        }
    }
    star
}

fn classify_search(tokens: &[Tok], index: usize) -> SearchShape {
    let mut depth = 0i32;
    let mut saw_in = false;
    let mut list_at = None;
    let mut predicate = false;
    for (offset, tok) in tokens.iter().enumerate().skip(index + 1) {
        match &tok.kind {
            Kind::Pipe | Kind::Semi | Kind::RBrace if depth == 0 => break,
            Kind::RParen if depth == 0 => break,
            Kind::LParen => {
                if saw_in && depth == 0 && list_at.is_none() {
                    list_at = Some(offset);
                }
                depth += 1;
            }
            Kind::RParen => {
                depth -= 1;
            }
            Kind::Word(word) if depth == 0 && word == "in" => {
                saw_in = true;
            }
            Kind::Word(word)
                if depth == 0 && word != "kind" && word != "isfuzzy" && word != "withsource" =>
            {
                predicate = true;
            }
            Kind::Star | Kind::String if depth == 0 => {
                predicate = true;
            }
            _ => {}
        }
    }
    if let Some(paren) = list_at {
        let stars = stars_in_list(tokens, paren);
        if stars.is_empty() {
            SearchShape::Scoped
        } else {
            SearchShape::Wildcard(stars)
        }
    } else if predicate {
        SearchShape::Unscoped
    } else {
        SearchShape::Scoped
    }
}

fn stars_in_list(tokens: &[Tok], paren_idx: usize) -> Vec<(usize, usize)> {
    let mut depth = 0i32;
    let mut stars = Vec::new();
    for (i, tok) in tokens.iter().enumerate().skip(paren_idx) {
        match &tok.kind {
            Kind::LParen => depth += 1,
            Kind::RParen => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            Kind::Star if depth == 1 && bare(tokens, i) => stars.push((tok.start, tok.end)),
            _ => {}
        }
    }
    stars
}

fn union_star(tokens: &[Tok], union_idx: usize) -> Option<(usize, usize)> {
    let mut depth = 0i32;
    for (i, tok) in tokens.iter().enumerate().skip(union_idx + 1) {
        match &tok.kind {
            Kind::Pipe | Kind::Semi | Kind::RBrace if depth == 0 => break,
            Kind::RParen if depth == 0 => break,
            Kind::LParen => depth += 1,
            Kind::RParen => depth -= 1,
            Kind::Star if depth == 0 && bare(tokens, i) => return Some((tok.start, tok.end)),
            _ => {}
        }
    }
    None
}

/// Whether the star at `i` stands alone: `*`, every table, not part of a
/// pattern that touches a name (`Sec*`, `*Events`), which names only the
/// tables it matches.
fn bare(tokens: &[Tok], i: usize) -> bool {
    let star = &tokens[i];
    let touches = |other: Option<&Tok>, at: bool| {
        other.is_some_and(|t| matches!(t.kind, Kind::Word(_)) && at)
    };
    let before = i.checked_sub(1).and_then(|j| tokens.get(j));
    let after = tokens.get(i + 1);
    !touches(before, before.is_some_and(|t| t.end == star.start))
        && !touches(after, after.is_some_and(|t| t.start == star.end))
}

fn push(
    out: &mut Vec<Diagnostic>,
    lines: &LineIndex,
    code: &str,
    message: String,
    start: usize,
    end: usize,
) {
    // The spans come from the query itself: never past its end.
    if start >= end {
        return;
    }
    let range = lines.range(ByteSpan::new(start, end));
    if out.iter().any(|d| d.code == code && d.range == range) {
        return;
    }
    out.push(Diagnostic::warning(code, message, range));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Dialect, analyze};
    use opentide_core::Severity;

    fn warnings(src: &str) -> Vec<Diagnostic> {
        analyze(src, Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Warning)
            .collect()
    }

    fn has(src: &str, code: &str) -> bool {
        warnings(src)
            .iter()
            .any(|d| d.code == code && d.message.contains(CITE))
    }

    /// The checks look a pipeline up by its span in an index, not with a
    /// scan of every pipeline per pipeline (#1424): thousands of `let`
    /// functions spent most of `analyze` in that scan.
    #[test]
    fn pipelines_are_looked_up_without_a_scan() {
        let mut src = String::from("let f0 = (x:long) { SigninLogs | extend c = x };\n");
        for i in 1..500 {
            src.push_str(&format!(
                "let f{i} = (x:long) {{ f{}(x) | where c > 1 }};\n",
                i - 1
            ));
        }
        src.push_str("f499(1) | where c > 2");
        crate::schema::tests::PIPELINES_SCANNED.with(|n| n.set(0));
        let _ = analyze(&src, Dialect::Sentinel);
        let scanned = crate::schema::tests::PIPELINES_SCANNED.with(std::cell::Cell::get);
        assert_eq!(scanned, 0, "pipelines scanned by `Analysis::pipeline`");
    }

    /// A word is a name, or a token that starts with a letter or `_`; any other token
    /// the lexer reads (an operator, a dot) is `Other`, so a `*` after it is no
    /// table (#3150's survivor).
    #[test]
    fn a_token_that_is_no_name_is_not_a_word() {
        use crate::syntax::SyntaxKind as K;
        let kind =
            |k: K, text: &str| format!("{:?}", scope_token(k, 0, text.len(), text).unwrap().kind);
        assert!(scope_token(K::WHITESPACE, 0, 1, " ").is_none());
        assert!(scope_token(K::COMMENT, 0, 4, "// x").is_none());
        assert_eq!(kind(K::STRING, "\"a\""), "String");
        assert_eq!(kind(K::QUOTED_IDENT, "['a b']"), "String");
        assert_eq!(kind(K::NUMBER, "2"), "Number");
        assert_eq!(kind(K::TIMESPAN, "10m"), "Number");
        assert_eq!(kind(K::STAR, "*"), "Star");
        assert_eq!(kind(K::PIPE, "|"), "Pipe");
        assert_eq!(kind(K::L_PAREN, "("), "LParen");
        assert_eq!(kind(K::R_PAREN, ")"), "RParen");
        assert_eq!(kind(K::SEMICOLON, ";"), "Semi");
        assert_eq!(kind(K::PLUS, "+"), "Other");
        assert_eq!(kind(K::DOT, "."), "Other");
        assert_eq!(kind(K::COMMA, ","), "Other");
        assert_eq!(kind(K::IDENT, "_x"), r#"Word("_x")"#);
        assert_eq!(kind(K::IDENT, "Abc"), r#"Word("Abc")"#);
        // A name may start with a digit.
        assert_eq!(kind(K::IDENT, "1x"), r#"Word("1x")"#);
    }

    #[test]
    fn where_not_first_after_table() {
        let src = "SecurityEvent | extend Computer = tolower(Computer) | where EventID == 4688";
        let found = warnings(src)
            .into_iter()
            .find(|d| d.code == codes::KQL_WHERE_NOT_FIRST)
            .expect("where warning");
        assert_eq!(found.severity, Severity::Warning);
        assert!(found.message.contains(CITE));
        assert!(found.range.end.character > found.range.start.character);
        assert!(!has(
            "SecurityEvent | where EventID == 4688 | extend Computer = Computer",
            codes::KQL_WHERE_NOT_FIRST
        ));
        assert!(!has(
            "SecurityEvent | filter EventID == 4688 | take 1",
            codes::KQL_WHERE_NOT_FIRST
        ));
    }

    /// #4891: a filter after an operator that makes or picks a row of each
    /// group asks something of that row. Only one on the group's own keys
    /// keeps the same rows when it comes first.
    #[test]
    fn a_filter_is_told_to_move_only_where_the_result_stays() {
        let late = |ops: &str| has(&format!("SigninLogs | {ops}"), codes::KQL_WHERE_NOT_FIRST);
        assert!(!has(
            "KELA_BrandControl_Incidents_CL\n\
             | summarize arg_max(TimeGenerated, *) by incidentId\n\
             | where status =~ 'in_review'",
            codes::KQL_WHERE_NOT_FIRST
        ));
        // What reads the rows' order in another statement is not in this pipeline.
        assert!(has(
            "let N = SigninLogs | extend n = row_number();\n\
             SigninLogs | extend A = 1 | where ResultType == 0",
            codes::KQL_WHERE_NOT_FIRST
        ));
        for ops in [
            // A row of each group, or of all.
            "summarize arg_max(TimeGenerated, *) by UserPrincipalName | where ResultType == 0",
            "summarize arg_min(TimeGenerated, *) by UserPrincipalName | where ResultType == 0",
            "summarize arg_max(TimeGenerated, ResultType) by UserPrincipalName | where ResultType == 0",
            "summarize take_any(*) by UserPrincipalName | where ResultType == 0",
            "summarize arg_max(TimeGenerated, *) | where ResultType == 0",
            // One column of the filter is no key.
            "summarize arg_max(TimeGenerated, *) by AppId | where AppId == 'x' and ResultType == 0",
            // The key is a part of the column.
            "summarize count() by bin(TimeGenerated, 1h) | where TimeGenerated > ago(1h)",
            // Not only the operator just before the filter.
            "summarize arg_max(TimeGenerated, *) by AppId | extend A = 1 | where ResultType == 0",
            // The default `join` keeps one left row for each key.
            "join (AuditLogs) on CorrelationId | where ResultType == 0",
            "join kind=innerunique (AuditLogs) on CorrelationId | where ResultType == 0",
            // Rows with no left side.
            "join kind=rightouter (AuditLogs) on CorrelationId | where ResultType == 0",
            "join kind=fullouter (AuditLogs) on CorrelationId | where CorrelationId == 'x'",
            // A plugin and a subquery do as they like with the rows.
            "evaluate bag_unpack(DeviceDetail) | where ResultType == 0",
            "partition by AppId (top 1 by TimeGenerated) | where ResultType == 0",
            // What `T` names would change.
            "as T | where ResultType == 0 | join kind=inner (T) on AppId",
            "top-nested 2 of AppId by count() | where AppId == 'x'",
            // The filter reads every column, or one only a string names.
            "summarize arg_max(TimeGenerated, *) by AppId | where * has 'x'",
            "summarize arg_max(TimeGenerated, *) by AppId | where pack_all() has 'x'",
            "summarize arg_max(TimeGenerated, *) by AppId | where column_ifexists('ResultType', '') == 'x'",
            "extend A = 1 | where column_ifexists('A', 0) == 1",
            "join (AuditLogs) on CorrelationId | where * has 'x'",
            // The other table's rows would all come through.
            "union AADNonInteractiveUserSignInLogs | where ResultType == 0",
            // Its series start and end where the rows do.
            "make-series count() on TimeGenerated step 1h by AppId | where AppId == 'x'",
            // The left side lost the column: the right one's is read.
            "project CorrelationId | join kind=inner (AuditLogs) on CorrelationId | where Result == 'x'",
            "project CorrelationId | join kind=inner (SigninLogs) on CorrelationId | where ResultType == 0",
            // A column made from one of the source's, under its name.
            "mv-expand todynamic(LocationDetails) | where LocationDetails.city == 'x'",
            "parse-kv ResultDescription as (ResultType:string) | where ResultType == 'x'",
            "parse ResultDescription with * 'x' ResultType:string | where ResultType == 'x'",
            "mv-apply p = LocationDetails on (extend ResultType = toint(p.id)) | where ResultType == 0",
        ] {
            assert!(!late(ops), "{ops}");
        }
        for ops in [
            "summarize arg_max(TimeGenerated, *) by AppId | where AppId == 'x'",
            "summarize count() by AppId, ['ResultType'] | where ResultType == 0 and AppId == 'x'",
            "distinct AppId, ResultType | where ResultType == 0",
            "join (AuditLogs) on CorrelationId | where CorrelationId == 'x'",
            "join (AuditLogs) on $left.AppId == $right.Identity | where AppId == 'x'",
            "join (AuditLogs) on $right.Identity == $left.AppId | where AppId == 'x'",
            "join kind=Inner (AuditLogs) on CorrelationId | where ResultType == 0",
            "join kind=leftanti (AuditLogs) on CorrelationId | where ResultType == 0",
            "lookup (AuditLogs) on CorrelationId | where ResultType == 0",
            "sort by TimeGenerated | where ResultType == 0",
            "mv-expand LocationDetails | where ResultType == 0",
            "extend A = 1 | summarize count() by AppId | where AppId == 'x'",
        ] {
            assert!(late(ops), "{ops}");
        }
        // A table no catalog lists, and names that are a table's or a
        // `let`'s too.
        let custom = |query: &str| has(query, codes::KQL_WHERE_NOT_FIRST);
        for query in [
            "A_CL | summarize arg_max(TimeGenerated, *) by Id | where Operation == 'x'",
            "A_CL | summarize arg_max(TimeGenerated, *) by Id | where Usage == 'x'",
            "let Status = 'x'; A_CL | summarize arg_max(TimeGenerated, *) by Id | where Status == 'x'",
            "let Status = 'x'; A_CL | extend Status = 'y' | where Status == 'x'",
            "A_CL | join kind=leftouter (B_CL) on Id | where isempty(Id1)",
            "A_CL | join kind=inner (SigninLogs) on Id | where ResultType == 0",
            "A_CL | lookup kind=leftouter (B_CL) on Id | where isnotempty(Tag)",
            "A_CL | mv-expand Items | where Items.x == 1",
            "A_CL | mv-expand with_itemindex=i Items | where i == 1",
            "A_CL | parse-kv Raw as (user:string) | where user == 'x'",
            "A_CL | parse Raw with * 'user=' user:string | where user == 'x'",
            "A_CL | extend tostring(EventID) | where EventID == '4688'",
            "A_CL | extend (a, b) = f(x) | where b == 1",
            "A_CL | project-rename New = Old | where New == 1",
        ] {
            assert!(!custom(query), "{query}");
        }
        for query in [
            "A_CL | summarize arg_max(TimeGenerated, *) by Id | where Id == 'x'",
            "A_CL | extend A = 1 | where Status == 'x'",
            "A_CL | sort by TimeGenerated | where Operation == 'x'",
            "A_CL | mv-expand Items | where Status == 'x'",
            "A_CL | join kind=leftanti (B_CL) on Id | where Status == 'x'",
        ] {
            assert!(custom(query), "{query}");
        }
    }

    #[test]
    fn unscoped_search_union_and_wildcard_table() {
        assert!(has("search \"error\"", codes::KQL_UNSCOPED_SEARCH));
        assert!(has("search *", codes::KQL_UNSCOPED_SEARCH));
        assert!(!has("search *", codes::KQL_WILDCARD_TABLE));
        assert!(!has(
            "search in (SecurityEvent) \"error\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(!has(
            "SecurityEvent | search \"error\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(has("union *", codes::KQL_UNSCOPED_UNION));
        assert!(!has(
            "SecurityEvent | union SecurityAlert",
            codes::KQL_UNSCOPED_UNION
        ));
        assert!(has("* | take 1", codes::KQL_WILDCARD_TABLE));
        // A product is no table: Kusto reads `2 * 3` as a query (#1650).
        assert!(!has("2 * 3", codes::KQL_WILDCARD_TABLE));
        assert!(!has("(2 * 3) | take 1", codes::KQL_WILDCARD_TABLE));
        assert!(has(
            "search in (SecurityEvent, *) \"error\"",
            codes::KQL_WILDCARD_TABLE
        ));
    }

    /// The scope checks read the query's tokens as the lexer does (#2915): a
    /// verbatim string takes a backslash as itself and `""` as a quote, a
    /// backslash before a line break leaves a string open to the end, and a
    /// `search` the lexer reads as code is one.
    #[test]
    fn the_scope_checks_read_strings_as_the_lexer_does() {
        // `@"a""\"` is one verbatim string: the `search` after it is a statement.
        assert!(has(
            "print @\"a\"\"\\\" ; search x ; \"z\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        // `@'a''\'` likewise.
        assert!(has(
            "print @'a''\\' ; search x ; 'z'",
            codes::KQL_UNSCOPED_SEARCH
        ));
        // A backslash before a line break leaves the string open: no `search`
        // follows it, only more of the string.
        assert!(!has(
            "print \"a\\\n\" ; search x",
            codes::KQL_UNSCOPED_SEARCH
        ));
        // A comment hides a `search`; a string's `//` is no comment.
        assert!(!has("print 1 // ; search x", codes::KQL_UNSCOPED_SEARCH));
        assert!(has("print \"//\" ; search x", codes::KQL_UNSCOPED_SEARCH));
        // A fenced string hides what it holds.
        assert!(!has(
            "print ```\n; search x\n```",
            codes::KQL_UNSCOPED_SEARCH
        ));
    }

    #[test]
    fn join_or_summarize_before_visible_project() {
        assert!(has(
            "SecurityEvent | join kind=inner SecurityAlert on EventID | project Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        // #109 B3: summarize already narrows its own output; never warned.
        assert!(!has(
            "SecurityEvent | where EventID == 4688 | summarize count() by Computer | project Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SigninLogs | summarize count() by UserPrincipalName | project UserPrincipalName",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SecurityEvent | join kind=inner SecurityAlert on EventID",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SecurityEvent | where EventID == 4688 | summarize count() by Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SecurityEvent | where EventID == 4688 | project Computer, EventID | summarize count() by Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SecurityEvent | project Computer, EventID | join kind=inner SecurityAlert on EventID",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
    }

    #[test]
    fn a_filter_on_a_column_an_earlier_operator_makes_cannot_move() {
        // #109 B2: Domain only exists after the extend.
        assert!(!has(
            "SigninLogs | extend Domain = tostring(split(UserPrincipalName, '@')[1]) | where Domain == 'example.com'",
            codes::KQL_WHERE_NOT_FIRST
        ));
        assert!(has(
            "SigninLogs | extend Domain = tostring(split(UserPrincipalName, '@')[1]) | where AppId == 'x'",
            codes::KQL_WHERE_NOT_FIRST
        ));
        // A custom table is still a table.
        assert!(has(
            "MyLog_CL | extend A = 1 | where B == 2",
            codes::KQL_WHERE_NOT_FIRST
        ));
        // A let is not a table reference.
        assert!(!has(
            "let base = SigninLogs | where ResultType == 0; base | extend A = 1 | where AppId == 'x'",
            codes::KQL_WHERE_NOT_FIRST
        ));
    }

    #[test]
    fn a_let_that_ends_in_project_is_narrow_where_it_is_used() {
        assert!(!has(
            "let base = SigninLogs | project UserPrincipalName, AppId; base | summarize count() by AppId | project AppId",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(has(
            "let base = SigninLogs | where ResultType == 0; base | join kind=inner AuditLogs on $left.AppId == $right.Id | project AppId",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
    }

    #[test]
    fn summarize_arg_max_star_needs_every_column() {
        assert!(!has(
            "SigninLogs | summarize arg_max(TimeGenerated, *) by UserPrincipalName | project UserPrincipalName, AppId",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SigninLogs | summarize Last = arg_min( TimeGenerated , * ) by UserPrincipalName | project UserPrincipalName",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
    }

    // #109 B2, the shapes from the issue comment.
    #[test]
    fn where_after_summarize_on_a_let_source_is_not_flagged() {
        assert!(!has(
            "let resolved = SigninLogs | project IPAddress, Asn = AutonomousSystemNumber;\n\
             resolved\n\
             | summarize AsnCount = dcount(Asn) by IPAddress\n\
             | where AsnCount == 1",
            codes::KQL_WHERE_NOT_FIRST
        ));
        // On a table, a filter on the summarize output cannot move either.
        assert!(!has(
            "SigninLogs | summarize AsnCount = dcount(AutonomousSystemNumber) by IPAddress | where AsnCount == 1",
            codes::KQL_WHERE_NOT_FIRST
        ));
    }

    #[test]
    fn where_on_a_column_from_the_right_side_of_a_join_is_not_flagged() {
        let src = "let resets = AuditLogs | project ResetTime = TimeGenerated, Upn = tostring(TargetResources[0].userPrincipalName);\n\
             SigninLogs\n\
             | join kind=inner resets on $left.UserPrincipalName == $right.Upn\n\
             | where TimeGenerated between (ResetTime .. (ResetTime + 1h))";
        assert!(!has(src, codes::KQL_WHERE_NOT_FIRST));
        // A right side that is a table: its columns are not the left table's.
        assert!(!has(
            "SigninLogs | join kind=inner (AuditLogs) on $left.UserPrincipalName == $right.Identity | where ActivityDisplayName has 'Add'",
            codes::KQL_WHERE_NOT_FIRST
        ));
        // A filter on the left table's own column still could move first.
        assert!(has(
            "SigninLogs | join kind=inner (AuditLogs) on $left.UserPrincipalName == $right.Identity | where ResultType == 0",
            codes::KQL_WHERE_NOT_FIRST
        ));
    }

    // #109 B3, the join shapes from the issue comment.
    #[test]
    fn join_on_narrow_inputs_is_not_flagged() {
        // The left input is a let that ends in project, summarize or distinct.
        for tail in [
            "project UserPrincipalName, AppId",
            "summarize count() by UserPrincipalName",
            "distinct UserPrincipalName",
        ] {
            let src = format!(
                "let base = SigninLogs | {tail}; base | join kind=inner AuditLogs on $left.UserPrincipalName == $right.Identity | project UserPrincipalName"
            );
            assert!(
                !has(&src, codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT),
                "{src}"
            );
        }
        // A union of such lets.
        assert!(!has(
            "let a = SigninLogs | project UserPrincipalName; let b = AADNonInteractiveUserSignInLogs | distinct UserPrincipalName;\n\
             union a, b | join kind=inner AuditLogs on $left.UserPrincipalName == $right.Identity | project UserPrincipalName",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        // A union with one wide leg is still wide.
        assert!(has(
            "let a = SigninLogs | project UserPrincipalName;\n\
             union a, AADNonInteractiveUserSignInLogs | join kind=inner AuditLogs on $left.UserPrincipalName == $right.Identity | project UserPrincipalName",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        // summarize or distinct earlier in the same pipeline.
        for narrow in [
            "summarize count() by UserPrincipalName",
            "distinct UserPrincipalName",
        ] {
            let src = format!(
                "SigninLogs | {narrow} | join kind=inner AuditLogs on $left.UserPrincipalName == $right.Identity | project UserPrincipalName"
            );
            assert!(
                !has(&src, codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT),
                "{src}"
            );
        }
        // A wide table straight into join still warns.
        assert!(has(
            "SigninLogs | where ResultType == 0 | join kind=inner (AuditLogs | where OperationName has 'Add') on $left.UserPrincipalName == $right.Identity | project UserPrincipalName, OperationName",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
    }

    #[test]
    fn no_cardinality_or_shufflekey_warning() {
        let src = "SecurityEvent | join hint.shufflekey=EventID SecurityAlert on EventID";
        let r = analyze(src, Dialect::Sentinel);
        assert!(r.diagnostics.iter().all(|d| {
            let msg = d.message.to_ascii_lowercase();
            !msg.contains("shuffle")
                && !msg.contains("cardinality")
                && !msg.contains("prefer lookup")
                && !d.code.contains("shuffle")
                && !d.code.contains("cardinality")
        }));
    }

    #[test]
    fn filtered_sentinel_hunt_is_clean() {
        let src = "\
SecurityEvent
| where EventID == 4688 and TimeGenerated > ago(1d)
| project Computer, EventID, TimeGenerated
| summarize count() by Computer";
        let r = analyze(src, Dialect::Sentinel);
        assert!(
            r.diagnostics.iter().all(|d| {
                !matches!(
                    d.code.as_str(),
                    codes::KQL_WHERE_NOT_FIRST
                        | codes::KQL_UNSCOPED_SEARCH
                        | codes::KQL_UNSCOPED_UNION
                        | codes::KQL_WILDCARD_TABLE
                        | codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
                )
            }),
            "{:?}",
            r.diagnostics
        );
        assert!(
            !r.diagnostics
                .iter()
                .any(|d| d.code == codes::KQL_PARSE_ERROR),
            "{:?}",
            r.diagnostics
        );
    }

    #[test]
    fn late_filter_is_named_and_a_leading_filter_is_clean() {
        let src = "SecurityEvent | extend Computer = tolower(Computer) | filter EventID == 4688";
        let found = warnings(src)
            .into_iter()
            .find(|d| d.code == codes::KQL_WHERE_NOT_FIRST)
            .expect("filter warning");
        assert!(found.message.contains("`filter`"), "{}", found.message);
        assert!(found.message.contains(CITE));
        assert!(!has(
            "SecurityEvent | filter EventID == 4688 | extend Computer = Computer",
            codes::KQL_WHERE_NOT_FIRST
        ));
    }

    #[test]
    fn project_keep_and_away_narrow_but_project_rename_does_not() {
        assert!(!has(
            "SecurityEvent | project-keep Computer, EventID | join kind=inner SecurityAlert on EventID | project Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(!has(
            "SecurityEvent | where EventID == 4688 | project-away CommandLine | summarize count() by Computer | project Computer",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(has(
            "SecurityEvent | where EventID == 4688 | join kind=inner SecurityAlert on EventID | project-away EventID",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
        assert!(has(
            "SecurityEvent | project-rename Host = Computer | join kind=inner SecurityAlert on EventID | project Host",
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT
        ));
    }

    #[test]
    fn comments_and_a_later_statement_do_not_leak_scope() {
        let commented = "// search \"error\"\n/* union * */\nSecurityEvent | take 1";
        assert!(
            warnings(commented).is_empty(),
            "comments must not warn: {:?}",
            warnings(commented)
        );
        assert!(!has(
            "SecurityEvent\n// note\n| where EventID == 4688",
            codes::KQL_WHERE_NOT_FIRST
        ));
        assert!(has(
            "SecurityEvent | take 1;\nsearch \"error\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(has(
            "search kind=case_sensitive \"error\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(
            has("search kind=simple", codes::KQL_UNSCOPED_SEARCH),
            "a kind value is not a table scope"
        );
        assert!(!has(
            "search kind=case_sensitive in (SecurityEvent) \"error\"",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(!has(
            "search in (SecurityEvent) *",
            codes::KQL_UNSCOPED_SEARCH
        ));
        assert!(!has(
            "search in (SecurityEvent) *",
            codes::KQL_WILDCARD_TABLE
        ));
        assert!(has("union withsource=Src *", codes::KQL_UNSCOPED_UNION));
        assert!(!has(
            "union (SecurityEvent, SecurityAlert)",
            codes::KQL_UNSCOPED_UNION
        ));
    }

    /// Each operator that only orders or adds rows' columns lets a filter on
    /// another column move ahead of it.
    #[test]
    fn a_filter_moves_ahead_of_project_serialize_rename_and_mv_apply() {
        for query in [
            "A_CL | project Status | where Status == 'x'",
            "A_CL | serialize | where Status == 'x'",
            "A_CL | project-rename New = Old | where Status == 'x'",
            "SigninLogs | mv-apply p = LocationDetails on (extend X = 1) | where ResultType == 0",
            // A key with an underscore is a key.
            "A_CL | join (B_CL) on $left.user_id == $right.Id | where user_id == 'x'",
            // A name in quotes is one column, not every column.
            "A_CL | sort by TimeGenerated | where column_ifexists('Status', '') == 'x'",
            // A column made in a `let`, or inside the filter's own subquery, is
            // not one an operator before the filter makes.
            "let x = SigninLogs | extend ResultType = 1; SigninLogs | sort by TimeGenerated | where AppId in ((x | project ResultType))",
            "SigninLogs | sort by TimeGenerated | where AppId in ((AuditLogs | extend ResultType = 1 | where ResultType == 1 | project ResultType))",
        ] {
            assert!(has(query, codes::KQL_WHERE_NOT_FIRST), "{query}");
        }
    }

    /// A filter that reads every column, or a column the source does not have,
    /// or a `join` whose keys a `where` hides (#5200), stays where it is.
    #[test]
    fn a_filter_that_reads_every_or_a_missing_column_is_not_told_to_move() {
        for query in [
            "A_CL | join (B_CL) where $left.Id == $right.Id | where Id == 'x'",
            "A_CL | sort by TimeGenerated | where * has 'x'",
            "A_CL | sort by TimeGenerated | where pack_all() has 'x'",
            "A_CL | sort by TimeGenerated | where column_ifexists(Name, '') == 'x'",
            "SigninLogs | sort by TimeGenerated | where Bogus == 1",
        ] {
            assert!(!has(query, codes::KQL_WHERE_NOT_FIRST), "{query}");
        }
    }

    /// A `search`'s own arguments end at a pipe outside parentheses, and not at
    /// one inside them; a `union`'s likewise.
    #[test]
    fn a_search_or_union_ends_at_a_pipe_outside_its_parentheses() {
        for query in [
            "search \"error\" | where Level in (\"a\")",
            "search (toscalar(print 1 | count) > 0) or \"x\"",
        ] {
            assert!(has(query, codes::KQL_UNSCOPED_SEARCH), "{query}");
        }
        assert!(has(
            "union (T | where x == 1), *",
            codes::KQL_UNSCOPED_UNION
        ));
        // A `union` after a pipe in a query too broken for its tree to say
        // that it starts one.
        assert!(has("T | ) | union *", codes::KQL_UNSCOPED_UNION));
        let rule = |query: &str| {
            crate::rule_findings(query, Dialect::Sentinel, crate::Profile::Rule).len()
        };
        assert_eq!(rule("search (toscalar(T | count) > 0) and *"), 1);
        assert_eq!(rule("search kind=simple \"x\" | project-keep *"), 0);
        assert_eq!(rule("T | ) | union *"), 1);
    }
}
