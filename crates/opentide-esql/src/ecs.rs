//! The indices an ES|QL query reads (`FROM`, `TS`), and the checks that
//! follow from them: ECS field types and near-miss names where every index
//! holds ECS documents (`logs-*` data streams; the fields `visibility.toml`
//! declares for an index pattern count as mapped there), and
//! `elastic_dataset_not_declared` where the workspace has elastic log sources.
//!
//! Field types are known only for columns the query reads straight from the
//! indices. The pipeline is followed command by command: a name `EVAL`,
//! `RENAME`, `DISSECT`, `GROK`, `ENRICH … WITH`, or `INLINE STATS` defines
//! is the query's own and is not checked. After `STATS`, or a command whose
//! columns the query text does not show (`LOOKUP JOIN`, `FORK`, `ENRICH`
//! without `WITH`, ...), nothing more is checked. Each branch of the `FORK`
//! reads the columns before it, so it is followed from there. A subquery
//! (`FROM (FROM logs-* | ...)`, `IN (FROM logs-* | ...)`) reads its own
//! indices, so it is a query of its own; what the query around a `FROM`
//! subquery does with its columns is not checked (#4809).
//!
//! What is an error is what the Verifier rejects: `LIKE` and `RLIKE` on a
//! column that is not a string, and a column passed to a function parameter
//! that takes no type of its kind (the catalog's parameter types). ES|QL
//! compares `text` with `==` and casts a string constant compared with an
//! `ip` or a date, so comparisons are never reported.

use crate::SyntaxNode;
use crate::catalog::Catalog;
use crate::check::gates::{
    SyntaxElement, first_token, nodes_after, parts, span_of, text_of as text,
};
use crate::check::{range, string_value};
use crate::columns::{
    Assignment, assignment, child_of, dissect_keys, grok_names, nodes, qualified_of as qualified,
    renamed,
};
use crate::syntax::SyntaxKind as K;
use crate::tree::Tree;
use opentide_core::{ByteSpan, Diagnostic};
use opentide_ecs::ValueType;
use std::collections::HashSet;

fn query_node(tree: &Tree) -> Option<SyntaxNode> {
    tree.syntax.children().find(|c| c.kind() == K::QUERY)
}

/// A query's commands, its source command first.
fn commands(query: &SyntaxNode) -> Vec<SyntaxNode> {
    parts(query)
        .into_iter()
        .filter_map(|p| p.into_node())
        .collect()
}

/// What a source command reads.
struct Sources {
    indices: Vec<(String, ByteSpan)>,
    subquery: bool,
}

/// Every index name or pattern the source command of `query` (or of a
/// subquery) reads itself, as written (`remote:logs-*::data`), with its span,
/// and whether it reads a subquery beside them. `None` when it does not start
/// with `FROM` or `TS`, or reads neither.
fn sources(query: &SyntaxNode, source: &str) -> Option<Sources> {
    let command = commands(query).into_iter().next()?;
    if !matches!(command.kind(), K::FROM_COMMAND | K::TS_COMMAND) {
        return None;
    }
    let mut out = Vec::new();
    let mut subquery = false;
    // Every node but the metadata is an index or a subquery.
    for (_, index) in nodes(&parts(&command)).filter(|(_, n)| n.kind() != K::METADATA) {
        if index.kind() == K::SOURCE_SUBQUERY {
            subquery = true;
            continue;
        }
        if index.kind() != K::INDEX_PATTERN {
            return None;
        }
        let raw = text(index, source);
        let span = span_of(index);
        if raw.starts_with('"') {
            // `FROM "logs-*,winlogbeat-*"`: one string, several names.
            let value = string_value(raw)?;
            out.extend(
                value
                    .split(',')
                    .map(str::trim)
                    .filter(|n| !n.is_empty())
                    .map(|n| (n.to_string(), span)),
            );
        } else {
            out.push((raw.to_string(), span));
        }
    }
    (subquery || !out.is_empty()).then_some(Sources {
        indices: out,
        subquery,
    })
}

/// The indices an ES|QL query reads from its `FROM` or `TS` command, as
/// written. `None` for `ROW`, `SHOW`, a subquery source, or a query that
/// does not parse.
pub fn source_indices(source: &str) -> Option<Vec<String>> {
    let tree = crate::tree::parse_tree(source)?;
    if tree.has_error() {
        return None;
    }
    sources(&query_node(&tree)?, source)
        .filter(|s| !s.subquery)
        .map(|s| s.indices.into_iter().map(|(n, _)| n).collect())
}

/// The dataset and ECS diagnostics `analyze_with` adds, for the query and its
/// `subqueries` (every one of the tree, in any order).
pub(crate) fn dataset_diagnostics(
    tree: &Tree,
    subqueries: &[SyntaxNode],
    source: &str,
) -> Vec<Diagnostic> {
    if tree.has_error() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut walker = Walker::new(source);
    for query in query_node(tree).iter().chain(subqueries) {
        let Some(Sources { indices, subquery }) = sources(query, source) else {
            continue;
        };
        out.extend(indices.iter().filter_map(|(name, span)| {
            opentide_ecs::index_not_declared(name, range(source, *span))
        }));
        let names: Vec<&str> = indices.iter().map(|(n, _)| n.as_str()).collect();
        // A subquery beside the indices brings in columns of its own.
        if !subquery && opentide_ecs::indices_are_ecs(&names) {
            opentide_ecs::with_declared_fields(&names, || walker.query(query));
        }
    }
    out.extend(walker.out);
    out
}

/// `ecs_type_mismatch` and `ecs_unknown_field` for a query as if every index
/// it reads held ECS documents. `analyze` adds them itself when the `FROM`
/// indices do; this entry point is for callers that know more.
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    crate::check::with_lines(source, || field_diagnostics(source))
}

fn field_diagnostics(source: &str) -> Vec<Diagnostic> {
    let Some(tree) = crate::tree::parse_tree(source) else {
        return Vec::new();
    };
    if tree.has_error() {
        return Vec::new();
    }
    let mut walker = Walker::new(source);
    let subqueries = tree
        .syntax
        .descendants()
        .filter(|n| n.kind() == K::SOURCE_SUBQUERY);
    for query in query_node(&tree).into_iter().chain(subqueries) {
        if sources(&query, source).is_some_and(|s| !s.subquery) {
            walker.query(&query);
        }
    }
    walker.out
}

/// A pipeline the walk is in, the query's or a `FORK` branch's: what is left
/// of it, and what was known where it started.
struct Pipeline {
    commands: std::vec::IntoIter<SyntaxNode>,
    /// The branches of the `FORK` it stopped at.
    branches: std::vec::IntoIter<SyntaxNode>,
    /// How many names were [`Walker::added`].
    added: usize,
    /// How many categories were pinned.
    pins: usize,
    open: bool,
    /// The [`Walker::types`] of the pipeline around it.
    types: Vec<(String, ByteSpan)>,
}

struct Walker<'s> {
    source: &'s str,
    catalog: &'static Catalog,
    /// Names the query itself defines; they shadow the index's columns.
    defined: HashSet<String>,
    /// The names of `defined` in the order they were added: a `FORK` branch
    /// takes its own back out, where a copy for each branch is quadratic.
    added: Vec<String>,
    out: Vec<Diagnostic>,
    /// The `event.category` values a `WHERE` pins with a positive equality.
    pins: Vec<String>,
    /// A pin is not a literal, so what it selects is open.
    open: bool,
    /// The `event.type` literals compared with a positive equality, to hint
    /// once the pipeline has said which categories it pins.
    types: Vec<(String, ByteSpan)>,
    /// The literals compared with columns that have allowed values.
    values: opentide_ecs::ValueChecks,
}

impl<'s> Walker<'s> {
    fn new(source: &'s str) -> Self {
        Self {
            source,
            catalog: Catalog::cached(),
            defined: HashSet::new(),
            added: Vec::new(),
            out: Vec::new(),
            pins: Vec::new(),
            open: false,
            types: Vec::new(),
            values: opentide_ecs::ValueChecks::default(),
        }
    }

    /// Follows a query, or a subquery, from its own indices' columns, and
    /// each branch of a `FORK` from the columns before it. A stack of its own
    /// and no recursion: a `FORK` nests as deep as the parser lets it.
    fn query(&mut self, query: &SyntaxNode) {
        let mut own = commands(query);
        if !own.is_empty() {
            own.remove(0);
        }
        let mut open = vec![self.enter(own)];
        while let Some(pipeline) = open.last_mut() {
            if let Some(command) = pipeline.commands.next() {
                if command.kind() == K::FORK_COMMAND {
                    let branches: Vec<SyntaxNode> = command
                        .children()
                        .filter(|n| n.kind() == K::FORK_BRANCH)
                        .collect();
                    pipeline.branches = branches.into_iter();
                }
                if !self.command(&command) {
                    pipeline.commands = Vec::new().into_iter();
                }
            } else if let Some(branch) = pipeline.branches.next() {
                let branch = self.enter(commands(&branch));
                open.push(branch);
            } else if let Some(pipeline) = open.pop() {
                self.leave(pipeline);
            }
        }
        // The values of the whole query, its branches' too: they are of one
        // index, and a subquery's say nothing of them.
        self.out.extend(std::mem::take(&mut self.values).finish());
    }

    /// Starts `commands` from what is known here.
    fn enter(&mut self, commands: Vec<SyntaxNode>) -> Pipeline {
        Pipeline {
            commands: commands.into_iter(),
            branches: Vec::new().into_iter(),
            added: self.added.len(),
            pins: self.pins.len(),
            open: self.open,
            types: std::mem::take(&mut self.types),
        }
    }

    /// Ends a pipeline: its `event.type` findings, then what it defined and
    /// pinned is forgotten.
    fn leave(&mut self, pipeline: Pipeline) {
        // An `event.type` no pinned `event.category` expects.
        if !self.open && !self.pins.is_empty() {
            for (value, span) in &self.types {
                if let Some(d) =
                    opentide_ecs::unexpected_event_type_diagnostic(&self.pins, value, false, || {
                        range(self.source, *span)
                    })
                {
                    self.out.push(d);
                }
            }
        }
        self.types = pipeline.types;
        for name in self.added.drain(pipeline.added..) {
            self.defined.remove(&name);
        }
        self.pins.truncate(pipeline.pins);
        self.open = pipeline.open;
    }

    fn define(&mut self, name: Option<String>) {
        if let Some(name) = name
            && self.defined.insert(name.clone())
        {
            self.added.push(name);
        }
    }

    /// Check one command and record what it defines. `false`: the columns
    /// after it are not known, so stop.
    fn command(&mut self, command: &SyntaxNode) -> bool {
        let own = parts(command);
        match command.kind() {
            K::WHERE_COMMAND | K::MV_EXPAND_COMMAND => {
                for (_, n) in nodes(&own) {
                    if command.kind() == K::WHERE_COMMAND {
                        self.pin_categories(n);
                    }
                    self.expression(n);
                }
                true
            }
            K::SORT_COMMAND => {
                // An order's key: its first node.
                let keys: Vec<SyntaxNode> = child_of(&own, K::ORDER_EXPRESSION)
                    .into_iter()
                    .filter_map(|c| nodes(&parts(c)).map(|(_, n)| n.clone()).next())
                    .collect();
                for key in keys {
                    self.expression(&key);
                }
                true
            }
            K::EVAL_COMMAND => {
                for field in child_of(&own, K::FIELD_ASSIGNMENT_OR_EXPRESSION) {
                    let Assignment { name, value, .. } = assignment(field);
                    if let Some(value) = value {
                        self.expression(&value);
                    }
                    let name = name.and_then(|n| qualified(&n, self.source));
                    self.define(name);
                }
                true
            }
            K::INLINE_STATS_COMMAND | K::STATS_COMMAND => {
                self.stats_command(&own, command.kind() == K::STATS_COMMAND)
            }
            K::KEEP_COMMAND | K::DROP_COMMAND => {
                for pattern in child_of(&own, K::NAME_PATTERN) {
                    self.name_pattern(pattern);
                }
                true
            }
            K::RENAME_COMMAND => self.rename_command(&own),
            K::DISSECT_COMMAND | K::GROK_COMMAND => {
                self.pattern_command(&own, command.kind() == K::DISSECT_COMMAND)
            }
            K::ENRICH_COMMAND => self.enrich_command(&own),
            K::LIMIT_COMMAND | K::SAMPLE_COMMAND | K::DEDUP_COMMAND => true,
            _ => false,
        }
    }

    /// `STATS` and `INLINE STATS`: the aggregates before `BY`, the groups
    /// after it. `STATS` leaves the columns unknown.
    fn stats_command(&mut self, own: &[SyntaxElement], is_stats: bool) -> bool {
        let by = first_token(own, &[K::BY_KW]);
        let aggregates = || -> Vec<SyntaxNode> {
            nodes(own)
                .filter(|(i, _)| by.is_none_or(|b| *i < b))
                .map(|(_, n)| n.clone())
                .collect()
        };
        let groups = || -> Vec<SyntaxNode> {
            by.map(|b| nodes_after(own, b).cloned().collect())
                .unwrap_or_default()
        };
        for aggregate in aggregates() {
            let Assignment { value, filter, .. } = assignment(&aggregate);
            if let Some(value) = value {
                self.expression(&value);
            }
            if let Some(filter) = filter {
                self.expression(&filter);
            }
        }
        for group in groups() {
            if let Some(value) = assignment(&group).value {
                self.expression(&value);
            }
        }
        if is_stats {
            return false;
        }
        for field in aggregates().into_iter().chain(groups()) {
            let name = assignment(&field)
                .name
                .and_then(|n| qualified(&n, self.source));
            self.define(name);
        }
        true
    }

    /// `RENAME`: both names of every clause are defined.
    fn rename_command(&mut self, own: &[SyntaxElement]) -> bool {
        for clause in child_of(own, K::RENAME_CLAUSE) {
            let (Some(old), Some(new)) = renamed(clause) else {
                return false;
            };
            let (Some(old_name), Some(new_name)) =
                (qualified(&old, self.source), qualified(&new, self.source))
            else {
                return false;
            };
            if old_name.contains('*') || new_name.contains('*') {
                return false;
            }
            self.name_pattern(&old);
            self.define(Some(old_name));
            self.define(Some(new_name));
        }
        true
    }

    /// `DISSECT` and `GROK`: the keys of the patterns are defined.
    fn pattern_command(&mut self, own: &[SyntaxElement], dissect: bool) -> bool {
        // The input, then the patterns (and a dissect's options).
        let mut kids = nodes(own).map(|(_, n)| n.clone());
        if let Some(input) = kids.next() {
            self.expression(&input);
        }
        for pattern in kids.filter(|n| n.kind() != K::COMMAND_OPTION) {
            let Some(value) = string_value(text(&pattern, self.source)) else {
                return false;
            };
            let keys = if dissect {
                dissect_keys(&value)
            } else {
                grok_names(&value)
            };
            let Some(keys) = keys else {
                return false;
            };
            for key in keys {
                self.define(Some(key));
            }
        }
        true
    }

    /// `ENRICH`: the target of every `WITH` clause is defined.
    fn enrich_command(&mut self, own: &[SyntaxElement]) -> bool {
        // The clauses follow `WITH`; the parser reads the policy
        // before it (`processing.rs`, `enrich`).
        let clauses: Vec<SyntaxNode> = first_token(own, &[K::WITH_KW])
            .map(|with| nodes_after(own, with).cloned().collect())
            .unwrap_or_default();
        if clauses.is_empty() {
            return false;
        }
        for clause in clauses {
            // `new = field`, or `field`: the first name either way.
            let name = (clause.kind() == K::ENRICH_WITH_CLAUSE)
                .then(|| nodes(&parts(&clause)).map(|(_, n)| n.clone()).next())
                .flatten()
                .and_then(|n| qualified(&n, self.source));
            let Some(name) = name.filter(|n| !n.contains('*')) else {
                return false;
            };
            self.define(Some(name));
        }
        true
    }

    /// A column the query reads from its indices: not one it defines, not a
    /// parameter, not a pattern.
    fn source_column(&self, node: &SyntaxNode) -> Option<String> {
        if node.kind() != K::QUALIFIED_NAME {
            return None;
        }
        let name = qualified(node, self.source)?;
        (!self.defined.contains(&name) && !name.contains('*')).then_some(name)
    }

    fn name_pattern(&mut self, node: &SyntaxNode) {
        let Some(name) = qualified(node, self.source) else {
            return;
        };
        if name.contains('*') || self.defined.contains(&name) {
            return;
        }
        if let Some(d) =
            opentide_ecs::unknown_field_diagnostic(&name, || range(self.source, span_of(node)))
        {
            self.out.push(d);
        }
    }

    fn expression(&mut self, node: &SyntaxNode) {
        // Each node with whether a `NOT` is above it.
        let mut stack = vec![(node.clone(), false)];
        while let Some((n, negated)) = stack.pop() {
            match n.kind() {
                // `IN (FROM …)` reads other indices.
                K::SOURCE_SUBQUERY | K::MAP_EXPRESSION => continue,
                K::QUALIFIED_NAME => {
                    if let Some(name) = self.source_column(&n)
                        && let Some(d) = opentide_ecs::unknown_field_diagnostic(&name, || {
                            range(self.source, span_of(&n))
                        })
                    {
                        self.out.push(d);
                    }
                    continue;
                }
                K::LIKE_EXPRESSION => self.like(&n),
                K::FUNCTION_CALL => self.function(&n),
                K::COMPARISON => self.values(&n, negated),
                K::IN_EXPRESSION => {
                    let not_in = first_token(&parts(&n), &[K::NOT_KW]).is_some();
                    self.values(&n, negated || not_in);
                }
                _ => {}
            }
            let negated = negated || n.kind() == K::NOT_EXPRESSION;
            stack.extend(n.children().map(|c| (c, negated)));
        }
    }

    /// The column and string literals of `field == "x"` (either side) or
    /// `field IN ("x", …)`: the values ECS allows for the column are checked
    /// where the query compares the column with a literal. `None` when the
    /// node is not such a comparison.
    fn literal_comparison(&self, node: &SyntaxNode) -> Option<(String, Vec<(String, ByteSpan)>)> {
        let own = parts(node);
        let operands: Vec<&SyntaxNode> = nodes(&own).map(|(_, n)| n).collect();
        match node.kind() {
            K::COMPARISON => {
                first_token(&own, &[K::EQ_EQ, K::NOT_EQ])?;
                let [left, right] = operands[..] else {
                    return None;
                };
                let (column, literal) = match (self.source_column(left), self.source_column(right))
                {
                    (Some(c), None) => (c, right),
                    (None, Some(c)) => (c, left),
                    _ => return None,
                };
                let value = self.string(literal)?;
                Some((column, vec![value]))
            }
            K::IN_EXPRESSION => {
                let (subject, list) = operands.split_first()?;
                let column = self.source_column(subject)?;
                let values: Option<Vec<_>> = list.iter().map(|n| self.string(n)).collect();
                Some((column, values?))
            }
            _ => None,
        }
    }

    /// A string literal's value and span.
    fn string(&self, node: &SyntaxNode) -> Option<(String, ByteSpan)> {
        (node.kind() == K::STRING)
            .then(|| string_value(text(node, self.source)).map(|v| (v, span_of(node))))
            .flatten()
    }

    /// `ecs_unknown_value` for a literal an ECS column with allowed values is
    /// compared with (`==`, `!=`, `IN`, `NOT IN`; `==` and `IN` compare the
    /// text as it is, so a wildcard is no pattern here); and the `event.type`
    /// literals of a positive comparison, kept for the hint.
    fn values(&mut self, node: &SyntaxNode, negated: bool) {
        let Some((column, values)) = self.literal_comparison(node) else {
            return;
        };
        let positive = !negated
            && (node.kind() == K::IN_EXPRESSION
                || first_token(&parts(node), &[K::EQ_EQ]).is_some());
        for (value, span) in values {
            if self
                .values
                .check(&column, &value, false, || range(self.source, span))
            {
                // A near miss of an allowed value is no value to hint.
            } else if column == "event.type" && positive {
                self.types.push((value, span));
            }
        }
    }

    /// The `event.category` values the top-level `AND` chain of a `WHERE`
    /// condition pins with `==` or `IN`; a pin that is not a literal list
    /// leaves the categories open.
    fn pin_categories(&mut self, condition: &SyntaxNode) {
        let mut stack = vec![condition.clone()];
        while let Some(n) = stack.pop() {
            match n.kind() {
                K::AND_EXPRESSION | K::PARENTHESIZED_EXPRESSION => stack.extend(n.children()),
                K::COMPARISON | K::IN_EXPRESSION => {
                    let own = parts(&n);
                    let is_in = n.kind() == K::IN_EXPRESSION;
                    let positive = if is_in {
                        first_token(&own, &[K::NOT_KW]).is_none()
                    } else {
                        first_token(&own, &[K::EQ_EQ]).is_some()
                    };
                    if !positive {
                        continue;
                    }
                    let subject = nodes(&own).map(|(_, c)| c).next();
                    if subject
                        .and_then(|s| self.source_column(s))
                        .is_none_or(|c| c != "event.category")
                    {
                        continue;
                    }
                    match self.literal_comparison(&n) {
                        Some((_, values)) => {
                            self.pins.extend(values.into_iter().map(|(v, _)| v));
                        }
                        None => self.open = true,
                    }
                }
                _ => {}
            }
        }
    }

    fn like(&mut self, node: &SyntaxNode) {
        let own = parts(node);
        let Some((_, left)) = nodes(&own).next() else {
            return;
        };
        let Some(name) = self.source_column(left) else {
            return;
        };
        let Some((value_type, type_name)) = opentide_ecs::field_type(&name) else {
            return;
        };
        if value_type != ValueType::String {
            let operator = first_token(&own, &[K::LIKE_KW, K::RLIKE_KW])
                .and_then(|at| own[at].as_token().map(|t| t.text().to_ascii_uppercase()))
                .unwrap_or_else(|| "LIKE".into());
            self.out.push(opentide_ecs::type_mismatch(
                &name,
                type_name,
                &format!("`{operator}`, which takes a string,"),
                range(self.source, span_of(left)),
            ));
        }
    }

    fn function(&mut self, node: &SyntaxNode) {
        // The fields of the query inside `KQL("…")` or `QSTR("…")` are the indices'.
        if let Some(query) = crate::embedded::query(node, self.source) {
            self.out.extend(query.ecs_diagnostics(self.source));
        }
        let own = parts(node);
        // The name, then the arguments (and an options map).
        let mut kids = nodes(&own).map(|(_, n)| n);
        let Some(name_node) = kids.next() else {
            return;
        };
        let display = text(name_node, self.source);
        let Some(row) = self.catalog.function(display) else {
            return;
        };
        // The catalog lists required parameters first; where the signature
        // starts with an optional one (`DATE_FORMAT([dateFormat], date)`),
        // positions do not match the list, so the call is not judged.
        let sig = &row.signature;
        let inner = sig
            .find('(')
            .zip(sig.rfind(')'))
            .and_then(|(a, b)| sig.get(a + 1..b))
            .unwrap_or("");
        let written: Vec<String> = inner
            .split(',')
            .map(|p| p.replace(['[', ']'], "").trim().to_string())
            .filter(|p| !p.is_empty() && p != "...")
            .collect();
        let listed: Vec<&str> = row.parameters.iter().map(|p| p.name.as_str()).collect();
        if written != listed {
            return;
        }
        let variadic = sig.contains("...");
        let arguments: Vec<&SyntaxNode> = kids.filter(|n| n.kind() != K::MAP_EXPRESSION).collect();
        let params = &row.parameters;
        for (i, argument) in arguments.iter().copied().enumerate() {
            // With an optional parameter before this one and fewer arguments
            // than parameters (`DATE_FORMAT(@timestamp)`), positions do not
            // say which parameter an argument fills.
            if arguments.len() < params.len() && params.iter().take(i + 1).any(|p| !p.required) {
                break;
            }
            let param = match params.get(i) {
                Some(p) => p,
                None if variadic && !params.is_empty() => &params[params.len() - 1],
                None => break,
            };
            let Some(column) = self.source_column(argument) else {
                continue;
            };
            let Some((value_type, type_name)) = opentide_ecs::field_type(&column) else {
                continue;
            };
            let accepted: Vec<ValueType> = param
                .types
                .iter()
                .filter_map(|t| ValueType::of_esql(t))
                .collect();
            // A parameter whose types the classes do not cover is not judged.
            if accepted.is_empty() || accepted.contains(&value_type) {
                continue;
            }
            self.out.push(opentide_ecs::type_mismatch(
                &column,
                type_name,
                &format!(
                    "it as `{}` of `{}` ({})",
                    param.name,
                    display.to_ascii_uppercase(),
                    param.types.join(", ")
                ),
                range(self.source, span_of(argument)),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{Severity, codes};

    fn codes_of(query: &str) -> Vec<(String, Severity)> {
        crate::analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code.starts_with("ecs_"))
            .map(|d| (d.code, d.severity))
            .collect()
    }

    fn mismatch(query: &str) -> bool {
        codes_of(query)
            .iter()
            .any(|(c, s)| c == codes::ECS_TYPE_MISMATCH && *s == Severity::Error)
    }

    #[test]
    fn like_on_an_ip_field() {
        let query = "FROM logs-* | WHERE source.ip LIKE \"10.*\"";
        let d: Vec<Diagnostic> = crate::analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::ECS_TYPE_MISMATCH)
            .collect();
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].severity, Severity::Error);
        assert!(d[0].message.contains("`ip`"), "{}", d[0].message);
        assert_eq!(d[0].range.start.character, 20);
        assert!(mismatch(
            "FROM logs-* | WHERE process.pid NOT RLIKE \"1.*\""
        ));
        assert!(mismatch("FROM logs-* | WHERE TO_LOWER(source.ip) == \"x\""));
        assert!(mismatch(
            "FROM logs-* | WHERE CIDR_MATCH(source.address, \"10.0.0.0/8\")"
        ));
        assert!(mismatch(
            "FROM logs-* | EVAL d = DATE_TRUNC(1 hour, source.ip)"
        ));
    }

    #[test]
    fn only_on_ecs_indices_and_source_columns() {
        for query in [
            // Not ECS, or not only ECS.
            "FROM winlogbeat-* | WHERE source.ip LIKE \"10.*\"",
            "FROM logs-*, winlogbeat-* | WHERE source.ip LIKE \"10.*\"",
            "FROM logs-*::failures | WHERE source.ip LIKE \"10.*\"",
            // The query's own column.
            "FROM logs-* | EVAL source.ip = TO_STRING(source.ip) | WHERE source.ip LIKE \"10.*\"",
            "FROM logs-* | STATS c = COUNT(*) BY source.ip | WHERE c > 1",
            // Valid: ES|QL compares text with `==`, casts a string to an ip.
            "FROM logs-* | WHERE message == \"x\" AND source.ip == \"10.0.0.1\"",
            "FROM logs-* | WHERE process.command_line.text LIKE \"*x*\"",
            "FROM logs-* | WHERE CIDR_MATCH(source.ip, \"10.0.0.0/8\") AND TO_LOWER(process.name) == \"x\"",
            "FROM logs-* | WHERE TO_STRING(source.ip)::keyword LIKE \"10.*\"",
            // DATE_FORMAT's format is optional and comes first.
            "FROM logs-* | EVAL d = DATE_FORMAT(@timestamp)",
            "FROM logs-* | EVAL d = DATE_FORMAT(\"yyyy-MM-dd\", @timestamp)",
            "FROM logs-* | STATS COUNT_DISTINCT(source.ip), VALUES(process.pid) BY host.name",
            "FROM logs-* | WHERE azure.signinlogs.properties.app LIKE \"x*\"",
        ] {
            assert!(codes_of(query).is_empty(), "{query}: {:?}", codes_of(query));
        }
    }

    #[test]
    fn near_misses_warn() {
        let found = codes_of("FROM logs-* | WHERE process.nmae == \"x\" | KEEP process.nmae");
        assert_eq!(
            found,
            vec![
                (codes::ECS_UNKNOWN_FIELD.to_string(), Severity::Warning),
                (codes::ECS_UNKNOWN_FIELD.to_string(), Severity::Warning)
            ]
        );
        assert!(
            codes_of("FROM logs-* | EVAL process.nmae = 1 | WHERE process.nmae > 0").is_empty()
        );
    }

    /// Each command's checks read its own parts: a STATS filter and group,
    /// a DISSECT input, a rename's old name, the names ENRICH defines, both
    /// sides of `AND` (the right one first, as the walk pops them), and the
    /// operator a type mismatch names.
    #[test]
    fn each_command_reads_its_own_parts() {
        let at = |query: &str| -> Vec<u32> {
            ecs_diagnostics(query)
                .iter()
                .inspect(|d| assert_eq!(d.code, codes::ECS_UNKNOWN_FIELD, "{query}"))
                .map(|d| d.range.start.character)
                .collect()
        };
        assert_eq!(
            at("FROM logs-* | STATS c = COUNT(*) WHERE process.nmae == \"a\""),
            [39]
        );
        assert_eq!(at("FROM logs-* | STATS COUNT(*) BY process.nmae"), [32]);
        assert_eq!(
            at("FROM logs-* | INLINE STATS c = MAX(a) BY g = process.nmae"),
            [45]
        );
        assert_eq!(at("FROM logs-* | DISSECT process.nmae \"%{a}\""), [22]);
        assert_eq!(at("FROM logs-* | RENAME process.nmae AS h"), [21]);
        assert_eq!(
            at("FROM logs-* | ENRICH p WITH process.nmae = city | WHERE process.nmae == \"a\""),
            [0; 0]
        );
        assert_eq!(
            at("FROM logs-* | WHERE process.nmae == \"a\" AND user.nmae == \"b\""),
            [44, 20]
        );
        // SORT's keys and MV_EXPAND's field are read.
        assert_eq!(at("FROM logs-* | SORT process.nmae DESC"), [19]);
        assert_eq!(at("FROM logs-* | MV_EXPAND process.nmae"), [24]);
        // A DISSECT option is no pattern: the walk goes on.
        assert_eq!(
            at(
                "FROM logs-* | DISSECT process.nmae \"%{a}\" append_separator = \",\" | WHERE user.nmae == \"y\""
            ),
            [22, 73]
        );
        // ENRICH defines its clauses' names, not its policy or match field.
        assert_eq!(
            at("FROM logs-* | ENRICH p ON host.nmae WITH c = x | WHERE process.nmae == \"a\""),
            [55]
        );
        // INLINE STATS defines its groups' names.
        assert_eq!(
            at(
                "FROM logs-* | INLINE STATS c = COUNT(*) BY host.nmae = host.name | WHERE host.nmae == \"a\""
            ),
            [0; 0]
        );
        let d = ecs_diagnostics("FROM logs-* | WHERE source.ip RLIKE \"a\"");
        assert!(d[0].message.contains("`RLIKE`"), "{}", d[0].message);
    }

    /// The text each ECS finding of `query` covers, with its code.
    fn found(query: &str) -> Vec<(String, String)> {
        crate::analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code.starts_with("ecs_"))
            .map(|d| {
                let at = |c: u32| usize::try_from(c).unwrap();
                let (start, end) = (at(d.range.start.character), at(d.range.end.character));
                (d.code, query.get(start..end).unwrap().to_owned())
            })
            .collect()
    }

    /// Each kind of ECS fault, in the query, a `FORK` branch, and a subquery
    /// of `FROM` and of `IN`, is found once (#4809).
    #[test]
    fn faults_are_found_in_branches_and_subqueries() {
        for (stage, code, at) in [
            (
                "WHERE process.nmae == \"a\"",
                codes::ECS_UNKNOWN_FIELD,
                "process.nmae",
            ),
            (
                "WHERE source.ip LIKE \"10.*\"",
                codes::ECS_TYPE_MISMATCH,
                "source.ip",
            ),
            (
                "WHERE event.outcome == \"sucess\"",
                codes::ECS_UNKNOWN_VALUE,
                "\"sucess\"",
            ),
            (
                "WHERE event.category == \"process\" AND event.type == \"connection\"",
                codes::ECS_UNEXPECTED_EVENT_TYPE,
                "\"connection\"",
            ),
        ] {
            let expected = vec![(code.to_owned(), at.to_owned())];
            for query in [
                format!("FROM logs-* | {stage}"),
                format!("FROM logs-* | FORK ({stage}) (LIMIT 1)"),
                format!("FROM logs-* | FORK (LIMIT 1) (LIMIT 2 | {stage})"),
                format!("FROM (FROM logs-* | {stage}), (FROM logs-*)"),
                format!("FROM other, (FROM logs-* | {stage}) | LIMIT 1"),
                format!("FROM (FROM (FROM logs-* | {stage}))"),
                format!(
                    "FROM logs-* | WHERE host.name IN (FROM logs-* | {stage} | KEEP host.name)"
                ),
            ] {
                assert_eq!(found(&query), expected, "{query}");
                assert_eq!(ecs_diagnostics(&query).len(), 1, "{query}");
            }
        }
    }

    #[test]
    fn a_branch_or_a_subquery_reads_only_what_it_can_see() {
        for query in [
            // The query's own columns are the branches' too.
            "FROM logs-* | EVAL process.nmae = 1 | FORK (WHERE process.nmae > 0) (LIMIT 1)",
            "FROM logs-* | FORK (EVAL process.nmae = 1 | WHERE process.nmae > 0) (LIMIT 1)",
            // The columns after a `FORK`, and of a subquery, are not known.
            "FROM logs-* | FORK (LIMIT 1) (LIMIT 2) | WHERE process.nmae == \"a\"",
            "FROM (FROM logs-*) | WHERE process.nmae == \"a\"",
            // A subquery reads its own indices.
            "FROM (FROM other | WHERE process.nmae == \"a\"), (FROM logs-*)",
            "FROM logs-* | WHERE host.name IN (FROM other | WHERE process.nmae == \"a\" | KEEP host.name)",
            // The pins of the query count in a branch, one that is open too.
            "FROM logs-* | WHERE event.category == \"network\" | FORK (WHERE event.type == \"connection\") (LIMIT 1)",
            "FROM logs-* | WHERE event.category == host.name | FORK (WHERE event.category == \"process\" AND event.type == \"connection\") (LIMIT 1)",
        ] {
            assert_eq!(found(query), [], "{query}");
        }
        // What one branch makes or pins is not the next one's.
        for (query, at) in [
            (
                "FROM logs-* | FORK (EVAL process.nmae = 1) (WHERE process.nmae == \"a\")",
                "process.nmae",
            ),
            (
                "FROM logs-* | WHERE event.category == \"process\" | FORK (WHERE event.category == \"network\") (WHERE event.type == \"connection\")",
                "\"connection\"",
            ),
            (
                "FROM logs-* | WHERE event.category == \"process\" | FORK (WHERE event.category == host.name) (WHERE event.type == \"connection\")",
                "\"connection\"",
            ),
            // A name the query made before the branch is still made after it.
            (
                "FROM (FROM logs-* | EVAL process.nmae = 1), (FROM logs-* | WHERE process.nmae == \"a\")",
                "process.nmae",
            ),
        ] {
            let found = found(query);
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].1, at, "{query}");
        }
        // The other spelling in a subquery says nothing of the query's own.
        let query = "FROM logs-* | WHERE event.outcome == \"Success\" AND host.name IN (FROM logs-* | WHERE event.outcome == \"success\" | KEEP host.name)";
        assert_eq!(found(query).len(), 1, "{query}");
        // A `ROW` has its own columns, not an index's.
        let query = "FROM logs-* | WHERE host.name IN (ROW process.nmae = \"a\" | WHERE process.nmae == \"a\")";
        assert_eq!(ecs_diagnostics(query), [], "{query}");
        let query = "FROM logs-* | EVAL process.nmae = 1 | FORK (EVAL process.nmae = 2) (WHERE process.nmae > 0)";
        assert_eq!(found(query), [], "{query}");
    }

    fn values_of(query: &str) -> Vec<Diagnostic> {
        crate::analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| {
                d.code == codes::ECS_UNKNOWN_VALUE || d.code == codes::ECS_UNEXPECTED_EVENT_TYPE
            })
            .collect()
    }

    #[test]
    fn a_near_miss_of_an_allowed_value_warns() {
        let query = "FROM logs-* | WHERE event.category == \"proces\"";
        let d = values_of(query);
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE);
        assert_eq!(d[0].severity, Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("process"));
        // The literal is the range: its quotes included.
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (38, 46)
        );
        // `analyze` adds it itself on ECS indices.
        assert!(
            codes_of(query).contains(&(codes::ECS_UNKNOWN_VALUE.to_string(), Severity::Warning))
        );
        for query in [
            "FROM logs-* | WHERE event.outcome != \"sucess\"",
            "FROM logs-* | WHERE \"sucess\" == event.outcome",
            "FROM logs-* | WHERE event.outcome IN (\"success\", \"faliure\")",
            "FROM logs-* | WHERE event.outcome NOT IN (\"sucess\")",
            // Case counts: ES|QL's `==` on a keyword is exact.
            "FROM logs-* | WHERE event.category == \"Process\"",
            "FROM logs-* | WHERE host.name == \"a\" AND (event.kind == \"alerts\")",
        ] {
            assert_eq!(values_of(query).len(), 1, "{query}: {:?}", values_of(query));
        }
    }

    #[test]
    fn allowed_literals_and_other_comparisons_are_not_values() {
        for query in [
            "FROM logs-* | WHERE event.category == \"process\" AND event.outcome IN (\"success\", \"failure\")",
            // Custom values, patterns and non-literals.
            "FROM logs-* | WHERE event.category == \"dns\"",
            "FROM logs-* | WHERE event.category LIKE \"proc*\"",
            "FROM logs-* | WHERE event.category == \"proc*\"",
            "FROM logs-* | WHERE event.category == other",
            "FROM logs-* | WHERE event.category == TO_LOWER(\"Proces\")",
            "FROM logs-* | WHERE event.category IN (\"proces\", x)",
            "FROM logs-* | WHERE event.category : \"proces\"",
            "FROM logs-* | WHERE event.category > \"proces\"",
            // A field without allowed values, and a near miss in a field's value.
            "FROM logs-* | WHERE process.name == \"proces\"",
            // Not ECS indices; the query's own column.
            "FROM winlogbeat-* | WHERE event.category == \"proces\"",
            "FROM logs-* | EVAL event.category = \"x\" | WHERE event.category == \"proces\"",
            "FROM logs-* | STATS c = COUNT(*) BY event.category | WHERE event.category == \"proces\"",
        ] {
            assert!(
                values_of(query).is_empty(),
                "{query}: {:?}",
                values_of(query)
            );
        }
    }

    #[test]
    fn a_declared_field_is_not_checked_for_values() {
        let _scope = opentide_core::datasets::scope_thread(Some(
            opentide_core::datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.*"
description = "Custom."
system = "elastic"

[logsources.columns]
"event.category" = { type = "keyword" }
"event.type" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        assert!(
            values_of("FROM logs-custom.* | WHERE event.category == \"proces\" AND event.type == \"strat\"")
                .is_empty()
        );
        assert!(
            values_of("FROM logs-custom.* | WHERE event.category == \"process\" AND event.type == \"connection\"")
                .is_empty()
        );
        assert_eq!(
            values_of("FROM logs-other-* | WHERE event.category == \"proces\"").len(),
            1
        );
    }

    #[test]
    fn an_event_type_the_pinned_category_does_not_expect_is_a_hint() {
        let query =
            "FROM logs-* | WHERE event.category == \"process\" AND event.type == \"connection\"";
        let d = values_of(query);
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE);
        assert_eq!(d[0].severity, Severity::Hint);
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (66, 78)
        );
        for query in [
            // Pinned by an earlier command, and by `IN`; the type by `IN` too.
            "FROM logs-* | WHERE event.category == \"process\" | WHERE event.type == \"connection\"",
            "FROM logs-* | WHERE event.category IN (\"process\", \"file\") AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category == \"process\" AND event.type IN (\"start\", \"connection\")",
            "FROM logs-* | WHERE (event.category == \"process\") AND (event.type == \"a\" OR event.type == \"connection\")",
            "FROM logs-* | WHERE event.type == \"connection\" AND event.category == \"process\"",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE, "{query}");
        }
    }

    #[test]
    fn an_event_type_is_not_hinted_without_a_certain_pin() {
        for query in [
            // Expected with the category, or with one of them.
            "FROM logs-* | WHERE event.category == \"process\" AND event.type == \"start\"",
            "FROM logs-* | WHERE event.category IN (\"process\", \"network\") AND event.type == \"connection\"",
            // No pin: an `OR`, a negation, `!=`, `NOT IN`, a pattern, `LIKE`, a custom category.
            "FROM logs-* | WHERE event.category == \"process\" OR event.type == \"connection\"",
            "FROM logs-* | WHERE NOT event.category == \"process\" AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category != \"process\" AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category NOT IN (\"process\") AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category LIKE \"proc*\" AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category == \"dns\" AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category IN (\"process\", x) AND event.type == \"connection\"",
            "FROM logs-* | WHERE event.category == \"process\" AND event.type != \"connection\"",
            "FROM logs-* | WHERE event.category == \"process\" AND NOT event.type == \"connection\"",
            "FROM logs-* | WHERE event.category == \"process\" AND event.type NOT IN (\"connection\")",
            // Not an ECS event type: custom, or a near miss for the value check.
            "FROM logs-* | WHERE event.category == \"process\" AND event.type == \"process_started\"",
            // A column the query defines is its own.
            "FROM logs-* | EVAL event.category = \"process\" | WHERE event.type == \"connection\"",
            "FROM logs-* | WHERE event.category == \"process\" | EVAL event.type = \"x\" | WHERE event.type == \"connection\"",
            // After STATS the columns are unknown.
            "FROM logs-* | WHERE event.category == \"process\" | STATS c = COUNT(*) BY event.type | WHERE event.type == \"connection\"",
        ] {
            assert!(
                values_of(query)
                    .iter()
                    .all(|d| d.code != codes::ECS_UNEXPECTED_EVENT_TYPE),
                "{query}: {:?}",
                values_of(query)
            );
        }
        // A near miss is the value check's.
        let d = values_of(
            "FROM logs-* | WHERE event.category == \"process\" AND event.type == \"strat\"",
        );
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE);
    }

    #[test]
    fn source_indices_as_written() {
        assert_eq!(
            source_indices("FROM logs-*, remote:logs-x::data METADATA _id | LIMIT 1"),
            Some(vec!["logs-*".into(), "remote:logs-x::data".into()])
        );
        assert_eq!(
            source_indices("FROM \"logs-a,logs-b\""),
            Some(vec!["logs-a".into(), "logs-b".into()])
        );
        assert_eq!(source_indices("ROW a = 1"), None);
    }

    #[test]
    fn both_spellings_of_a_value_are_a_known_difference() {
        for query in [
            "FROM logs-* | WHERE event.outcome IN (\"success\", \"Success\")",
            "FROM logs-* | WHERE event.outcome == \"Success\" OR event.outcome == \"success\"",
        ] {
            assert!(values_of(query).is_empty(), "{query}");
        }
        assert_eq!(
            values_of("FROM logs-* | WHERE event.outcome == \"Success\"").len(),
            1
        );
    }
}
