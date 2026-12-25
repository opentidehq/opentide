//! The checks of a hunt's pipelines, and what they know of the pipeline the walk is in: which
//! stages came before, whether a field is still the event's, the names defined and used so far.
//!
//! The walk is preorder, so a pipeline is entered at its node (the query, a subquery, a branch)
//! and left at the first element that is not below it, and so is a stage. What a stage changes
//! for the stages after it is applied when it is left ([`Pipeline::leave_stage`]).
//!
//! An unknown command ends what the engine knows of the pipeline: after it nothing is reported
//! that depends on the stages before.
//!
//! Verus: out of scope (rule 5): the spec's search profile mirrors what SentinelOne accepts

use super::{Finding, Frame, Walker, first_significant, span, with_ast};
use crate::ast;
use crate::catalog::Catalog;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{ByteSpan, Severity, codes};
use opentide_parse::ast::AstNode;
use std::collections::HashSet;

/// Commands that write to the tenant and that SentinelOne's linter knows, though its reference
/// describes none of them: not unknown.
const WRITE_COMMANDS: [&str; 5] = [
    "deletelookup",
    "appendlookup",
    "outputlookup",
    "writelookup",
    "savedataset",
];

/// What the walk of a hunt keeps: the pipelines it is in, outermost first, and what is decided
/// for the whole query.
#[derive(Default)]
pub(super) struct Hunt<'s> {
    pipelines: Vec<Pipeline<'s>>,
    /// The first `nolimit`.
    nolimit: Option<ByteSpan>,
    /// There is a membership subquery.
    member: bool,
}

/// A stage the walk is in, or the last one it was.
#[derive(Clone, Copy)]
struct Stage {
    kind: K,
    /// How deep its node is in the tree.
    depth: usize,
    /// Its command, or its `|` when it has none.
    command: ByteSpan,
}

/// One pipeline: the query, a subquery or a branch of `join` or `union`.
#[expect(
    clippy::struct_excessive_bools,
    reason = "facts that hold independently: a pipeline is not in one state of a few"
)]
struct Pipeline<'s> {
    /// How deep its node is in the tree.
    depth: usize,
    /// It has an initial filter.
    initial: bool,
    /// How many stages the walk has entered.
    stages: usize,
    /// The stage the walk is in; `None` in the initial filter and between stages.
    stage: Option<Stage>,
    /// The last stage the walk has left.
    last: Option<Stage>,
    /// The rows are still events: a field is the event's, not a column a stage made.
    raw: bool,
    /// A comparison with `null` is refused: no `limit`, `group` or `lookup` yet, and no `join`.
    null_refused: bool,
    /// A `sort` came before.
    sorted: bool,
    /// A `group`, `sort` or `limit` came before.
    capped: bool,
    /// An `or` stands in the initial filter.
    saw_or: bool,
    /// The `field = literal` comparisons of the initial filter's top-level AND chain.
    equalities: Vec<super::Equality>,
    /// The names `let` defined.
    lets: HashSet<&'s str>,
    /// The names `let`, `parse`, `lookup` and a lambda defined.
    defined: HashSet<&'s str>,
    /// Every name read or defined so far.
    used: HashSet<&'s str>,
}

impl Pipeline<'_> {
    /// Applies what the stage the walk leaves changes for the stages after it.
    fn leave_stage(&mut self) {
        let Some(stage) = self.stage.take() else {
            return;
        };
        self.last = Some(stage);
        match stage.kind {
            K::GROUP_STAGE => {
                self.raw = false;
                self.null_refused = false;
                self.capped = true;
            }
            K::LIMIT_STAGE => {
                self.null_refused = false;
                self.capped = true;
            }
            K::SORT_STAGE => {
                self.sorted = true;
                self.capped = true;
            }
            K::LOOKUP_STAGE => self.null_refused = false,
            K::TOP_STAGE | K::UNKNOWN_STAGE => {
                self.raw = false;
                self.null_refused = false;
                self.sorted = true;
            }
            K::COLUMNS_STAGE
            | K::JOIN_STAGE
            | K::UNION_STAGE
            | K::TRANSPOSE_STAGE
            | K::DATASET_STAGE
            | K::DATASOURCE_STAGE => self.raw = false,
            _ => {}
        }
    }
}

impl<'s> Hunt<'s> {
    fn pipeline(&self) -> Option<&Pipeline<'s>> {
        self.pipelines.last()
    }

    /// The stage the walk is in; `None` in an initial filter.
    pub(super) fn stage(&self) -> Option<K> {
        self.pipeline()?.stage.map(|s| s.kind)
    }

    /// Whether the rows are events and `name` is a field of theirs: nothing defined it.
    pub(super) fn is_event_field(&self, name: &str) -> bool {
        let root = name.split_once('.').map_or(name, |(first, _)| first);
        self.pipeline()
            .is_some_and(|p| p.raw && !p.defined.contains(name) && !p.defined.contains(root))
    }

    /// Whether SentinelOne refuses a comparison with `null` here.
    pub(super) fn refuses_null(&self) -> bool {
        self.pipeline().is_some_and(|p| p.null_refused)
    }

    /// Notes an `or`, which matters in an initial filter.
    pub(super) fn saw_or(&mut self) {
        if let Some(p) = self.pipelines.last_mut().filter(|p| p.stages == 0) {
            p.saw_or = true;
        }
    }

    /// The part of the hyphenated `name` that is a name used before, so that the hyphen could be a
    /// minus: of its first two parts, as SentinelOne's linter reads them.
    pub(super) fn ambiguous<'n>(&self, name: &'n str) -> Option<&'n str> {
        let p = self.pipeline()?;
        if !matches!(
            p.stage?.kind,
            K::LET_STAGE | K::GROUP_STAGE | K::COLUMNS_STAGE
        ) || name.contains('\\')
            || p.defined.contains(name)
            || Catalog::cached().field(name).is_some()
        {
            return None;
        }
        let word = |part: &str| {
            part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && !part.contains(':')
        };
        let (first, rest) = name.split_once('-')?;
        let second = rest.split_once('-').map_or(rest, |(second, _)| second);
        if !(word(first) && word(second)) {
            return None;
        }
        [first, second]
            .into_iter()
            .find(|part| p.used.contains(part))
    }
}

impl Walker<'_> {
    /// Leaves the stages and the pipelines the element at `depth` is not in.
    pub(super) fn leave(&mut self, depth: usize) {
        while let Some(p) = self
            .hunt
            .as_mut()
            .and_then(|hunt| hunt.pipelines.last_mut())
        {
            if p.stage.is_some_and(|stage| stage.depth >= depth) {
                p.leave_stage();
            }
            if p.depth < depth {
                return;
            }
            self.decide_initial();
            if let Some(hunt) = &mut self.hunt {
                hunt.pipelines.pop();
            }
        }
    }

    /// The checks of a whole hunt, when the walk has ended.
    pub(super) fn finish_hunt(&mut self) {
        self.leave(0);
        let Some(hunt) = &self.hunt else { return };
        if let Some(nolimit) = hunt.nolimit.filter(|_| hunt.member) {
            self.error(
                codes::S1QL_NOLIMIT_SUBQUERY,
                "`nolimit` and a membership subquery cannot stand in one query: SentinelOne refuses \
                 it; drop one of the two"
                    .to_owned(),
                nolimit,
            );
        }
    }

    /// `s1ql_contradiction` of the initial filter the walk has left: one for each pipeline.
    fn decide_initial(&mut self) {
        let Some(p) = self
            .hunt
            .as_mut()
            .and_then(|hunt| hunt.pipelines.last_mut())
        else {
            return;
        };
        let equalities = std::mem::take(&mut p.equalities);
        if !p.saw_or
            && let Some((path, at)) = super::contradicted(&equalities).into_iter().next()
        {
            self.contradiction(&path, at, "query");
        }
    }

    /// What the walk does at a node of a hunt before the checks it shares with a rule body.
    pub(super) fn enter(&mut self, node: &SyntaxNode, depth: usize, above: &[Frame]) {
        let kind = node.kind();
        match kind {
            K::QUERY | K::SUBQUERY | K::BRANCH => {
                if kind == K::SUBQUERY {
                    self.subquery(node);
                }
                self.enter_pipeline(node, depth);
            }
            K::ASSIGNMENT => with_ast(node, |n: ast::Assignment| self.assignment(&n, above)),
            K::CALL => with_ast(node, |n: ast::Call| self.aggregate(&n, above)),
            K::FIELD => with_ast(node, |n: ast::Field| self.quoted_keys(&n)),
            K::COMPARISON => with_ast(node, |n: ast::Comparison| self.presence(&n, above)),
            K::LAMBDA => self.define_children(node),
            _ if kind.is_stage() => self.enter_stage(node, depth),
            _ => {}
        }
    }

    fn enter_pipeline(&mut self, node: &SyntaxNode, depth: usize) {
        let initial = node.children().next().filter(|c| !c.kind().is_stage());
        if let Some(first) = initial.as_ref().and_then(first_significant) {
            self.bare_star(&first);
        }
        let equalities = match initial.clone().and_then(ast::Expr::cast) {
            Some(expr) => self.equalities_of(&expr),
            None => Vec::new(),
        };
        if let Some(hunt) = &mut self.hunt {
            hunt.pipelines.push(Pipeline {
                depth,
                initial: initial.is_some(),
                stages: 0,
                stage: None,
                last: None,
                raw: true,
                null_refused: true,
                sorted: false,
                capped: false,
                saw_or: false,
                equalities,
                lets: HashSet::new(),
                defined: HashSet::new(),
                used: HashSet::new(),
            });
        }
    }

    fn enter_stage(&mut self, node: &SyntaxNode, depth: usize) {
        let command = node
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .find(|t| t.kind() == K::COMMAND);
        let at = span(
            command
                .as_ref()
                .map_or(node.text_range(), SyntaxToken::text_range),
        );
        self.decide_initial();
        let Some(hunt) = &mut self.hunt else { return };
        let Some(p) = hunt.pipelines.last_mut() else {
            return;
        };
        let first = p.stages == 0 && !p.initial;
        let kind = node.kind();
        p.stages += 1;
        p.stage = Some(Stage {
            kind,
            depth,
            command: at,
        });
        // A stage after one that must be the last: said once, of the one that must.
        let misplaced = p
            .last
            .take()
            .filter(|last| matches!(last.kind, K::TRANSPOSE_STAGE | K::COMPARE_STAGE));
        match kind {
            K::JOIN_STAGE if first => p.null_refused = false,
            K::NOLIMIT_STAGE => {
                hunt.nolimit.get_or_insert(at);
            }
            _ => {}
        }
        if let Some(last) = misplaced {
            let name = self.source.get(last.command.start..last.command.end);
            self.error(
                codes::S1QL_COMMAND_POSITION,
                format!(
                    "`{}` must be the last command of the query: SentinelOne refuses a stage after it",
                    name.unwrap_or_default()
                ),
                last.command,
            );
        }
        if matches!(kind, K::JOIN_STAGE | K::UNION_STAGE) && !first {
            let name = command.as_ref().map_or("", SyntaxToken::text).to_owned();
            self.error(
                codes::S1QL_COMMAND_POSITION,
                format!(
                    "`{name}` must be the first command of its query, with no filter before it: \
                     SentinelOne answers HTTP 400 `{name} can only be used as the first command`"
                ),
                at,
            );
        }
        match kind {
            K::UNKNOWN_STAGE => {
                if let Some(command) = command {
                    self.unknown_command(&command);
                }
            }
            K::LOOKUP_STAGE => {
                for column in node.children().filter(|c| c.kind() == K::LOOKUP_COLUMN) {
                    self.define_children(&column);
                }
            }
            K::PARSE_STAGE => self.define_format(node),
            _ => {}
        }
    }

    /// `s1ql_unknown_command`, with the command that is meant: `limit` for `head`, else a near miss.
    fn unknown_command(&mut self, command: &SyntaxToken) {
        let word = command.text().to_ascii_lowercase();
        let catalog = Catalog::cached();
        if catalog.command(&word).is_some() || WRITE_COMMANDS.contains(&word.as_str()) {
            return;
        }
        let meant = if word == "head" || word == "take" {
            Some("limit")
        } else {
            opentide_core::suggest::closest(&word, catalog.commands.iter().map(|c| c.name.as_str()))
        };
        let hint = meant
            .map(|m| format!("; did you mean `{m}`?"))
            .unwrap_or_default();
        self.findings.push(Finding {
            code: codes::S1QL_UNKNOWN_COMMAND,
            severity: Severity::Error,
            message: format!(
                "`{0}` is not a command: SentinelOne answers HTTP 400 `Unknown command [{0}]`{hint}",
                command.text()
            ),
            span: span(command.text_range()),
            suggestion: meant.map(str::to_owned),
        });
    }

    /// The names a node holds as tokens of its own (a lookup's columns, a lambda's parameters).
    fn define_children(&mut self, node: &SyntaxNode) {
        for token in node
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
        {
            let quotes = match token.kind() {
                K::IDENT => 0,
                K::STRING => 1,
                _ => continue,
            };
            let at = span(token.text_range());
            self.define(ByteSpan::new(at.start + quotes, at.end - quotes));
        }
    }

    fn define(&mut self, at: ByteSpan) {
        let source = self.source;
        if let Some(p) = self
            .hunt
            .as_mut()
            .and_then(|hunt| hunt.pipelines.last_mut())
            && let Some(name) = source.get(at.start..at.end)
        {
            p.defined.insert(name);
        }
    }

    /// The names a `parse` format extracts: `$name$`, `$name=pattern$`, `$name{options}$`. Every
    /// name after a `$` counts: one too many only keeps a hint back.
    fn define_format(&mut self, stage: &SyntaxNode) {
        let Some(format) = stage.children().find(|c| c.kind() == K::LITERAL) else {
            return;
        };
        let from = usize::from(format.text_range().start());
        let source = self.source;
        let text = source
            .get(from..usize::from(format.text_range().end()))
            .unwrap_or_default();
        for (at, _) in text.match_indices('$') {
            let start = from + at + 1;
            let rest = source.get(start..).unwrap_or_default();
            let len = rest
                .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.')))
                .unwrap_or(rest.len());
            self.define(ByteSpan::new(start, start + len));
        }
    }

    /// A name of the pipeline, read or defined: what `s1ql_ambiguous_hyphen` compares with.
    pub(super) fn note_name(&mut self, token: &SyntaxToken, parent: K) {
        if matches!(parent, K::CALL | K::METHOD_CALL | K::SOURCE_NAME) {
            return;
        }
        let at = span(token.text_range());
        let source = self.source;
        if let Some(p) = self
            .hunt
            .as_mut()
            .and_then(|hunt| hunt.pipelines.last_mut())
            && let Some(name) = source.get(at.start..at.end)
        {
            p.used.insert(name);
        }
    }

    /// The checks of `name = value`: a name `let` has defined, `columns *`, and a value that is `*`.
    fn assignment(&mut self, n: &ast::Assignment, above: &[Frame]) {
        let Some(stage) = above.last().map(|f| f.kind) else {
            return;
        };
        let name = n.name();
        if stage == K::LET_STAGE
            && let Some(name) = name.as_ref().filter(|t| t.kind() == K::IDENT)
        {
            let at = span(name.text_range());
            let source = self.source;
            let text = source.get(at.start..at.end).unwrap_or_default();
            let again = self
                .hunt
                .as_mut()
                .and_then(|hunt| hunt.pipelines.last_mut())
                .is_some_and(|p| {
                    p.defined.insert(text);
                    !p.lets.insert(text)
                });
            if again {
                self.error(
                    codes::S1QL_DUPLICATE_LET,
                    format!(
                        "`{text}` is already defined by `let` in this pipeline: SentinelOne answers \
                         HTTP 400 `duplicate definition of field`; use a new name"
                    ),
                    at,
                );
            }
        }
        if let Some(ast::Expr::AllFields(star)) = n.value() {
            let at = span(star.syntax().text_range());
            if name.is_some() {
                if matches!(stage, K::LET_STAGE | K::COLUMNS_STAGE) {
                    self.presence_error(at);
                }
            } else if stage == K::COLUMNS_STAGE {
                self.error(
                    codes::S1QL_COLUMNS_STAR,
                    "`columns *` is refused by SentinelOne (HTTP 400): name the columns".to_owned(),
                    at,
                );
            }
        }
    }

    /// The checks of a call that are a hunt's: `first()` and `last()` with no `sort` before, a
    /// quoted name in `any()`, and `count(distinct x)`.
    fn aggregate(&mut self, n: &ast::Call, above: &[Frame]) {
        let Some(name) = n.name() else { return };
        let word = name.text().to_ascii_lowercase();
        let at = span(name.text_range());
        match word.as_str() {
            "first" | "last" => {
                let unsorted = self
                    .hunt
                    .as_ref()
                    .and_then(Hunt::pipeline)
                    .is_some_and(|p| {
                        !p.sorted && p.stage.is_some_and(|s| s.kind == K::GROUP_STAGE)
                    });
                if unsorted {
                    self.error(
                        codes::S1QL_FIRST_LAST_WITHOUT_SORT,
                        format!(
                            "`{word}()` needs a `sort` before the `group` (SentinelOne: `requires a \
                             previous sort command`); add one, or use `min_by` or `max_by`"
                        ),
                        at,
                    );
                }
            }
            "count" => {
                if let Some(ast::Expr::AndExpr(and)) =
                    n.arg_list().and_then(|args| args.exprs().next())
                    && let Some(ast::Expr::Field(first)) = and.exprs().next()
                    && self
                        .text(first.syntax().text_range())
                        .eq_ignore_ascii_case("distinct")
                {
                    self.error(
                        codes::S1QL_UNKNOWN_FUNCTION,
                        "`count(distinct …)` is not a form SentinelOne reads: count distinct values \
                         with `estimate_distinct(…)`"
                            .to_owned(),
                        span(first.syntax().text_range()),
                    );
                }
            }
            // Outside a filter `any(…)` is the aggregate, whose argument is any value; compared, it
            // is the field list again.
            "any" | "all" if above.last().is_some_and(|f| f.kind == K::COMPARISON) => {
                for arg in n.arg_list().iter().flat_map(ast::ArgList::exprs) {
                    if let ast::Expr::Literal(lit) = arg {
                        self.quoted_field(&lit);
                    }
                }
            }
            _ => {}
        }
    }

    /// `s1ql_dot_quote`.
    fn quoted_keys(&mut self, n: &ast::Field) {
        let refused = self
            .hunt
            .as_ref()
            .and_then(Hunt::stage)
            .is_some_and(|stage| matches!(stage, K::COLUMNS_STAGE | K::GROUP_STAGE | K::LET_STAGE));
        if !refused {
            return;
        }
        for key in n.quoted_keys() {
            self.error(
                codes::S1QL_DOT_QUOTE,
                "a quoted key after a dot is refused by SentinelOne in this stage (HTTP 400); write \
                 the flattened field name"
                    .to_owned(),
                span(key.syntax().text_range()),
            );
        }
    }

    /// `s1ql_presence_in_expression` for a comparison with `*`.
    fn presence(&mut self, n: &ast::Comparison, above: &[Frame]) {
        if above.last().is_some_and(|f| f.place.computed)
            && n.operator()
                .is_some_and(|op| matches!(op.kind(), K::EQ | K::EQ_EQ))
            && matches!(n.rhs(), Some(ast::Operand::Expr(ast::Expr::AllFields(_))))
        {
            self.presence_error(span(n.syntax().text_range()));
        }
    }

    fn presence_error(&mut self, at: ByteSpan) {
        self.error(
            codes::S1QL_PRESENCE_IN_EXPRESSION,
            "`= *` is a filter's: in a value SentinelOne answers HTTP 400 `Don't understand [*]`; \
             write `field != null` for presence, `field == null` for absence"
                .to_owned(),
            at,
        );
    }

    /// The checks of a query in parentheses: one that is named, one that comes too late.
    fn subquery(&mut self, node: &SyntaxNode) {
        let member = node
            .parent()
            .and_then(ast::Comparison::cast)
            .is_some_and(|n| {
                n.operator().is_some_and(|op| op.kind() == K::IN_KW)
                    && n.rhs().is_some_and(|rhs| rhs.syntax() == node)
            });
        if !member {
            self.error(
                codes::S1QL_NAMED_SUBQUERY,
                "a query in parentheses cannot be given a name: SentinelOne does not support it; \
                 write the values, or use `join`"
                    .to_owned(),
                span(node.text_range()),
            );
            return;
        }
        let Some(hunt) = &mut self.hunt else { return };
        hunt.member = true;
        if hunt.pipeline().is_some_and(|p| p.capped) {
            self.error(
                codes::S1QL_SUBQUERY_POSITION,
                "a subquery after `group`, `sort` or `limit` is refused by SentinelOne (HTTP 400 \
                 `subqueries can't be used after group, sort, or limit`); filter with it before them"
                    .to_owned(),
                span(node.text_range()),
            );
        }
    }
}
