//! A whole query: which event variables it has, what each condition of
//! `events` reads, the joins, `match`, `outcome`, `condition` and what comes
//! after them.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::ast::{self, Expr};
use opentide_yaral::{SyntaxKind as K, SyntaxNode};

use super::clauses::written_of;
use super::expr::{accessors, chain, unparen};
use super::fields::{self, Raw, Source};
use super::kinds::Typed;
use super::{Ctx, Lowering, span};
use crate::form::{Aggregate, Plan, Predicate, Term};
use crate::seal::Connective;

/// The sections of a query, gathered.
pub(super) struct Parts {
    /// The whole of it.
    pub(super) at: ByteSpan,
    pub(super) statements: Vec<ast::Statement>,
    pub(super) matched: Vec<(ByteSpan, ast::MatchClause)>,
    pub(super) outcome: Vec<ast::Statement>,
    pub(super) condition: Vec<ast::Statement>,
    pub(super) options: Vec<ast::OptionEntry>,
    pub(super) export: Vec<(ByteSpan, ast::ExportSection)>,
    pub(super) dedup: Vec<(ByteSpan, ast::DedupSection)>,
    pub(super) order: Vec<(ByteSpan, ast::OrderSection)>,
    pub(super) limit: Vec<(ByteSpan, ast::LimitSection)>,
    pub(super) select: Vec<(ByteSpan, Vec<Expr>)>,
    pub(super) unselect: Vec<(ByteSpan, Vec<Expr>)>,
    pub(super) setup: Vec<ByteSpan>,
}

impl Parts {
    pub(super) fn empty(at: ByteSpan) -> Self {
        Self {
            at,
            statements: Vec::new(),
            matched: Vec::new(),
            outcome: Vec::new(),
            condition: Vec::new(),
            options: Vec::new(),
            export: Vec::new(),
            dedup: Vec::new(),
            order: Vec::new(),
            limit: Vec::new(),
            select: Vec::new(),
            unselect: Vec::new(),
            setup: Vec::new(),
        }
    }

    pub(super) fn of_rule(rule: &ast::RuleDeclaration) -> Self {
        let mut parts = Self::empty(span(rule.syntax()));
        for section in rule.sections() {
            parts.add(section);
        }
        parts
    }

    pub(super) fn of_stage(stage: &ast::Stage) -> Self {
        let mut parts = Self::empty(span(stage.syntax()));
        if let Some(events) = stage.search_events() {
            parts.statements.extend(events.statements());
        }
        for section in stage.sections() {
            parts.add(section);
        }
        parts
    }

    pub(super) fn of_search(search: &ast::SearchQuery) -> Self {
        let mut parts = Self::empty(span(search.syntax()));
        if let Some(events) = search.search_events() {
            parts.statements.extend(events.statements());
        }
        for section in search.sections() {
            parts.add(section);
        }
        parts
    }

    /// Whether there is nothing that reads or says what to read.
    pub(super) fn is_empty(&self) -> bool {
        self.statements.is_empty()
            && self.matched.is_empty()
            && self.outcome.is_empty()
            && self.condition.is_empty()
            && self.dedup.is_empty()
            && self.limit.is_empty()
            && self.select.is_empty()
    }

    pub(super) fn add(&mut self, section: ast::Section) {
        let at = span(section.syntax());
        match section {
            ast::Section::MetaSection(_) => {}
            ast::Section::EventsSection(s) => self.statements.extend(s.statements()),
            ast::Section::MatchSection(s) => {
                if let Some(clause) = s.match_clause() {
                    self.matched.push((at, clause));
                }
            }
            ast::Section::OutcomeSection(s) => self.outcome.extend(s.statements()),
            ast::Section::ConditionSection(s) => self.condition.extend(s.statements()),
            ast::Section::OptionsSection(s) => self.options.extend(s.option_entries()),
            ast::Section::ExportSection(s) => self.export.push((at, s)),
            ast::Section::DedupSection(s) => self.dedup.push((at, s)),
            ast::Section::OrderSection(s) => self.order.push((at, s)),
            ast::Section::LimitSection(s) => self.limit.push((at, s)),
            ast::Section::SelectSection(s) => self.select.push((at, s.exprs().collect())),
            ast::Section::UnselectSection(s) => self.unselect.push((at, s.exprs().collect())),
            ast::Section::SetupSection(_) => self.setup.push(at),
        }
    }
}

/// A condition of `events`, and the inputs it reads.
pub(super) struct Conjunct {
    pub(super) expr: Expr,
    pub(super) reads: BTreeSet<usize>,
}

/// An equality between two inputs, the key of a join.
pub(super) struct Pair {
    pub(super) left: usize,
    pub(super) right: usize,
    pub(super) terms: (Term, Term),
}

/// What the condition asks of an event variable.
#[derive(Debug, Default, Clone, Copy)]
pub(super) struct Asked {
    /// Some part holds only of an event that exists.
    pub(super) bounded: bool,
    /// Some part holds also where there is none.
    pub(super) unbounded: bool,
}

/// The variable an expression is about, and how.
pub(super) fn counted(expr: &Expr) -> Option<(String, bool)> {
    let expr = unparen(expr.clone());
    match &expr {
        Expr::Variable(v) => {
            let name = v
                .variable_token()?
                .text()
                .trim_start_matches('$')
                .to_owned();
            Some((name, false))
        }
        Expr::CountRef(c) => {
            let name = c
                .count_ref_token()?
                .text()
                .trim_start_matches('#')
                .to_owned();
            Some((name, true))
        }
        _ => None,
    }
}

/// Whether `condition` `expr` also holds where its variable has no event:
/// `!$e`, `not $e`, `#e = 0`, `#e < n`, `#e <= n`, `#e >= 0`.
pub(super) fn part_of(expr: &Expr) -> Option<(String, bool)> {
    let expr = unparen(expr.clone());
    match &expr {
        Expr::Variable(_) | Expr::CountRef(_) => Some((counted(&expr)?.0, false)),
        Expr::NotExpr(not) => Some((counted(&not.operand()?)?.0, true)),
        Expr::UnaryExpr(u) => Some((counted(&u.operand()?)?.0, true)),
        Expr::Comparison(c) => {
            let (left, right) = (c.left()?, c.right()?);
            let op = c.op()?.text().to_owned();
            let number = |e: &Expr| match unparen(e.clone()) {
                Expr::Literal(l) => l.integer_token()?.text().parse::<i64>().ok(),
                _ => None,
            };
            let (name, n, op) = match (
                counted(&left),
                number(&right),
                counted(&right),
                number(&left),
            ) {
                (Some((name, true)), Some(n), _, _) => (name, n, op),
                (_, _, Some((name, true)), Some(n)) => {
                    let swapped = match op.as_str() {
                        "<" => ">",
                        "<=" => ">=",
                        ">" => "<",
                        ">=" => "<=",
                        other => other,
                    };
                    (name, n, swapped.to_owned())
                }
                _ => return None,
            };
            let holds_of_none = match op.as_str() {
                "=" => n == 0,
                "!=" => n != 0,
                "<" => n > 0,
                "<=" => n >= 0,
                ">" => false,
                _ => n <= 0,
            };
            Some((name, holds_of_none))
        }
        _ => None,
    }
}

/// The event variables, tables and bare fields a node reads, in order.
pub(super) fn variables_of(node: &SyntaxNode, out: &mut Vec<(String, Option<Root0>)>) {
    for found in node.descendants() {
        match found.kind() {
            K::UDM_FIELD => {
                let Some(field) = ast::UdmField::cast(found) else {
                    continue;
                };
                let Some(token) = field.variable().and_then(|v| v.variable_token()) else {
                    continue;
                };
                let name = token.text().trim_start_matches('$').to_owned();
                let root = root0(accessors(field.accessors()).first());
                out.push((name, root));
            }
            K::BARE_FIELD => {
                let Some(field) = ast::BareField::cast(found) else {
                    continue;
                };
                let first = field.root().map(|t| Raw::Name(t.text().to_owned()));
                out.push((String::new(), root0(first.as_ref())));
            }
            K::DATA_TABLE_COLUMN => {
                // `in %table.column` reads the column, not a row of the table.
                let within = found.parent().is_some_and(|p| p.kind() == K::IN_EXPR);
                if within {
                    continue;
                }
                if let Some(token) = ast::DataTableColumn::cast(found)
                    .and_then(|c| c.table())
                    .and_then(|t| t.reference_list_token())
                {
                    out.push((
                        format!("%{}", token.text().trim_start_matches('%')),
                        Some(Root0::Table),
                    ));
                }
            }
            _ => {}
        }
    }
}

/// The data source a path starts with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root0 {
    Graph,
    Detection,
    Table,
}

pub(super) fn root0(first: Option<&Raw>) -> Option<Root0> {
    match first {
        Some(Raw::Name(n)) if n == "graph" => Some(Root0::Graph),
        Some(Raw::Name(n)) if n == "detection" => Some(Root0::Detection),
        _ => None,
    }
}

impl Lowering<'_, '_> {
    /// Finds every event variable, table and bare field, and makes its input.
    pub(super) fn scan(&mut self, parts: &Parts) {
        let mut found: Vec<(String, Option<Root0>)> = Vec::new();
        for statement in &parts.statements {
            variables_of(statement.syntax(), &mut found);
        }
        for statement in parts.outcome.iter().chain(&parts.condition) {
            variables_of(statement.syntax(), &mut found);
        }
        for (_, clause) in &parts.matched {
            variables_of(clause.syntax(), &mut found);
        }
        for (_, section) in &parts.dedup {
            variables_of(section.syntax(), &mut found);
        }
        for (_, exprs) in parts.select.iter().chain(&parts.unselect) {
            for e in exprs {
                variables_of(e.syntax(), &mut found);
            }
        }
        for (_, order) in &parts.order {
            variables_of(order.syntax(), &mut found);
        }
        for statement in &parts.statements {
            if let ast::Statement::CrossJoin(cross) = statement {
                for v in cross.variables() {
                    if let Some(t) = v.variable_token() {
                        found.push((t.text().trim_start_matches('$').to_owned(), None));
                    }
                }
            }
        }
        let mut names: Vec<(String, Source)> = Vec::new();
        for (name, root) in found {
            let source = if self.stages.contains_key(&name) {
                Source::Stage(name.clone())
            } else {
                match root {
                    Some(Root0::Graph) => Source::Graph,
                    Some(Root0::Detection) => Source::Detections,
                    Some(Root0::Table) => Source::Table(name.trim_start_matches('%').to_owned()),
                    None => Source::Events,
                }
            };
            match names.iter_mut().find(|(n, _)| *n == name) {
                Some((_, held)) if *held == Source::Events && source != Source::Events => {
                    *held = source;
                }
                Some(_) => {}
                None => names.push((name, source)),
            }
        }
        // Events come first, then what they are joined with.
        names.sort_by_key(|(_, s)| {
            !matches!(s, Source::Events | Source::Detections | Source::Stage(_))
        });
        for (name, source) in names {
            let at = parts.at;
            self.inputs.push(fields::Input::new(&name, source, at));
        }
        if self.inputs.is_empty() {
            self.inputs
                .push(fields::Input::new("", Source::Events, parts.at));
        }
    }

    /// The inputs an expression reads, through its placeholders.
    pub(super) fn reads_of(&mut self, expr: &Expr) -> BTreeSet<usize> {
        let mut found = Vec::new();
        variables_of(expr.syntax(), &mut found);
        let mut reads: BTreeSet<usize> = found
            .iter()
            .filter_map(|(name, _)| self.input_named(name))
            .collect();
        for name in placeholder_names(expr.syntax()) {
            if let Some(found) = self.placeholders.get(&name)
                && !found.inputs.iter().any(|i| reads.contains(i))
                && let Some(first) = found.inputs.first()
            {
                reads.insert(*first);
            }
        }
        reads
    }

    pub(super) fn placeholder_is_known(&self, expr: &Expr) -> bool {
        placeholder_names(expr.syntax())
            .iter()
            .all(|n| self.placeholders.contains_key(n) || self.outcomes.contains(n))
    }

    pub(super) fn is_event_variable(&self, name: &str) -> bool {
        self.input_named(name).is_some()
    }
}

/// The variables an expression names that are not fields.
pub(super) fn placeholder_names(node: &SyntaxNode) -> Vec<String> {
    node.descendants()
        .filter(|n| n.kind() == K::VARIABLE)
        .filter(|n| n.parent().is_none_or(|p| p.kind() != K::UDM_FIELD))
        .filter_map(ast::Variable::cast)
        .filter_map(|v| v.variable_token())
        .map(|t| t.text().trim_start_matches('$').to_owned())
        .collect()
}

/// The name of a bare `$x`.
pub(super) fn bare_variable(expr: &Expr) -> Option<String> {
    match unparen(expr.clone()) {
        Expr::Variable(v) => Some(
            v.variable_token()?
                .text()
                .trim_start_matches('$')
                .to_owned(),
        ),
        _ => None,
    }
}

/// What later stages have to know of a stage.
pub(super) struct Stage {
    /// Its columns' types, by name.
    pub(super) columns: BTreeMap<String, Typed>,
    /// Its window, if it has one: the seconds of a tumbling one, whose rows
    /// are each inside one block of a longer one.
    pub(super) window: Option<Option<i64>>,
}

/// The plan of a query, whose parts `session` is told of as they are read, and
/// what a later stage has to know of it.
pub(super) fn assemble(l: &mut Lowering<'_, '_>, parts: &Parts) -> (Plan, Stage) {
    l.scan(parts);
    let match_names = l.match_names(parts);
    for statement in &parts.outcome {
        if let ast::Statement::Expr(Expr::Comparison(c)) = statement
            && let Some(name) = c.left().as_ref().and_then(bare_variable)
        {
            l.outcomes.insert(name);
        }
    }
    l.keys = match_names.iter().map(|(n, _)| n.clone()).collect();
    let events = l.events(parts);
    let mut rest = Rest::default();
    l.group_keys(parts, &match_names, &mut rest);
    let outcomes = l.outcome(parts, !rest.keys.is_empty());
    let condition = l.condition(
        parts,
        !rest.keys.is_empty() || !outcomes.aggregates.is_empty(),
    );
    let window = rest
        .window
        .as_ref()
        .map(|w| (w.kind == WindowKind::Tumbling).then_some(w.seconds))
        .or_else(|| {
            parts
                .matched
                .iter()
                .any(|(_, m)| m.match_window().is_some())
                .then_some(None)
        });
    let mut columns = std::mem::take(&mut l.defined);
    for (name, expr) in &match_names {
        let typed = match expr {
            Some(expr) => l.typed(expr),
            None => l.typed_placeholder(name),
        };
        columns.insert(name.clone(), typed);
    }
    let plan = l.materialize(parts, events, rest, outcomes, condition);
    (plan, Stage { columns, window })
}

/// The inputs' filters, and the order in which they are joined.
pub(super) struct Events {
    pub(super) filters: Vec<Vec<Predicate>>,
    /// Columns that stand for placeholders, set on an input in this order.
    pub(super) bound: Vec<Vec<(String, Term, ByteSpan)>>,
    pub(super) pairs: Vec<Pair>,
    pub(super) wheres: Vec<Conjunct>,
}

/// What `match` makes of the joined rows.
#[derive(Default)]
pub(super) struct Rest {
    pub(super) keys: Vec<(String, Term)>,
    /// The inputs that the window's bins or hops go on.
    pub(super) window: Option<Window>,
    pub(super) at: Option<ByteSpan>,
}

/// The window of `match`.
#[derive(Clone)]
pub(super) struct Window {
    pub(super) seconds: i64,
    pub(super) kind: WindowKind,
    pub(super) at: ByteSpan,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum WindowKind {
    Tumbling,
    Hop,
    After(usize),
    Before(usize),
}

pub(super) struct Outcomes {
    pub(super) aggregates: Vec<Aggregate>,
    /// Columns made after the group, in their order.
    pub(super) after: Vec<(String, Term, ByteSpan)>,
    /// Columns made of each row, where nothing is grouped.
    pub(super) rows: Vec<(String, Term, ByteSpan)>,
}

pub(super) struct Conditions {
    /// The filters above the group or above the joins.
    pub(super) filters: Vec<(Predicate, ByteSpan)>,
    /// The variables that may have no event.
    pub(super) absent: BTreeSet<usize>,
    /// The condition lets an event be missing in one branch only.
    pub(super) either: bool,
}

impl Lowering<'_, '_> {
    /// The names `match` groups by, with the expression that reads each.
    pub(super) fn match_names(&mut self, parts: &Parts) -> Vec<(String, Option<Expr>)> {
        let mut out: Vec<(String, Option<Expr>)> = Vec::new();
        for (_, clause) in &parts.matched {
            for field in clause.field_refs() {
                let (name, expr) = match field {
                    ast::FieldRef::Variable(v) => (
                        v.variable_token()
                            .map(|t| t.text().trim_start_matches('$').to_owned())
                            .unwrap_or_default(),
                        None,
                    ),
                    ast::FieldRef::UdmField(f) => {
                        let e = Expr::UdmField(f);
                        (written_of(&e), Some(e))
                    }
                    ast::FieldRef::BareField(f) => {
                        let e = Expr::BareField(f);
                        (written_of(&e), Some(e))
                    }
                };
                if !out.iter().any(|(n, _)| *n == name) {
                    out.push((name, expr));
                }
            }
        }
        out
    }

    /// The conditions of `events`, sorted into filters, keys and the rest.
    pub(super) fn events(&mut self, parts: &Parts) -> Events {
        let mut out = Events {
            filters: self.inputs.iter().map(|_| Vec::new()).collect(),
            bound: self.inputs.iter().map(|_| Vec::new()).collect(),
            pairs: Vec::new(),
            wheres: Vec::new(),
        };
        let mut conjuncts: Vec<Expr> = Vec::new();
        for statement in &parts.statements {
            match statement {
                ast::Statement::CrossJoin(cross) => {
                    self.session.stage(span(cross.syntax()));
                    self.session.leave_out(
                        span(cross.syntax()),
                        "a join with no keys is made of the inputs this names",
                    );
                }
                // The lines of a section are one `and`, so an `and` written on
                // one of them is a part of the same chain.
                ast::Statement::Expr(expr) => conjuncts.extend(chain(expr, Connective::All)),
            }
        }
        for conjunct in &conjuncts {
            self.tell(conjunct, 0);
        }
        let used = self.definitions(&conjuncts, &mut out);
        for (expr, used) in conjuncts.into_iter().zip(used) {
            if used {
                continue;
            }
            let reads = self.reads_of(&expr);
            match reads.len() {
                0 | 1 => {
                    let input = reads.first().copied().unwrap_or(0);
                    let made = self.truth(&expr, Ctx::Below(input), 0);
                    if let Some(filters) = out.filters.get_mut(input) {
                        filters.push(made);
                    }
                }
                _ => {
                    if let Some(pair) = self.pair_of(&expr) {
                        out.pairs.push(pair);
                    } else {
                        out.wheres.push(Conjunct { expr, reads });
                    }
                }
            }
        }
        out
    }

    /// Binds placeholders: `$x = $e.field`. Which conditions did that.
    pub(super) fn definitions(&mut self, conjuncts: &[Expr], out: &mut Events) -> Vec<bool> {
        let mut used = vec![false; conjuncts.len()];
        loop {
            let mut progress = false;
            for (n, conjunct) in conjuncts.iter().enumerate() {
                if used.get(n).copied().unwrap_or(true) {
                    continue;
                }
                let Expr::Comparison(c) = unparen(conjunct.clone()) else {
                    continue;
                };
                if c.op().is_none_or(|t| t.text() != "=") || c.nocase_token().is_some() {
                    continue;
                }
                let (Some(left), Some(right)) = (c.left(), c.right()) else {
                    continue;
                };
                for (side, other) in [(&left, &right), (&right, &left)] {
                    let Some(name) = bare_variable(side) else {
                        continue;
                    };
                    if self.is_event_variable(&name)
                        || self.outcomes.contains(&name)
                        || matches!(unparen(other.clone()), Expr::Literal(_))
                        || placeholder_names(other.syntax()).contains(&name)
                        || !self.placeholder_is_known(other)
                    {
                        continue;
                    }
                    let reads = self.reads_of(other);
                    if reads.len() != 1 {
                        continue;
                    }
                    let Some(input) = reads.first().copied() else {
                        continue;
                    };
                    let held = self.placeholders.get(&name).cloned().unwrap_or_default();
                    if held.inputs.contains(&input) {
                        continue;
                    }
                    let other = unparen(other.clone());
                    let made = !matches!(other, Expr::UdmField(_) | Expr::BareField(_))
                        && bare_variable(&other).is_none();
                    let zero = match &other {
                        Expr::UdmField(_) | Expr::BareField(_) => {
                            self.locate(&other).map(|(_, p)| p.zero)
                        }
                        _ => bare_variable(&other)
                            .and_then(|x| self.placeholders.get(&x))
                            .and_then(|p| p.zero.clone()),
                    };
                    let typed = self.typed(&other);
                    let value = self.value(&other, Ctx::Below(input), 0);
                    let at = span(conjunct.syntax());
                    if let Some(bound) = out.bound.get_mut(input) {
                        bound.push((format!("$ph.{name}"), value, at));
                    }
                    let entry = self.placeholders.entry(name).or_default();
                    entry.inputs.push(input);
                    entry.made |= made;
                    entry.typed.get_or_insert(typed);
                    if entry.zero.is_none() {
                        entry.zero = zero;
                    }
                    if let Some(u) = used.get_mut(n) {
                        *u = true;
                    }
                    progress = true;
                    break;
                }
            }
            if !progress {
                return used;
            }
        }
    }

    /// An equality between two inputs, which is a key of their join.
    pub(super) fn pair_of(&mut self, expr: &Expr) -> Option<Pair> {
        let Expr::Comparison(c) = unparen(expr.clone()) else {
            return None;
        };
        if c.op()?.text() != "=" || c.nocase_token().is_some() || self.search {
            return None;
        }
        let (left, right) = (c.left()?, c.right()?);
        let (a, b) = (self.reads_of(&left), self.reads_of(&right));
        let (&[a], &[b]) = (
            a.into_iter().collect::<Vec<_>>().as_slice(),
            b.into_iter().collect::<Vec<_>>().as_slice(),
        ) else {
            return None;
        };
        if a == b {
            return None;
        }
        let at = self.session.place(span(expr.syntax()));
        let left = self.value(&left, Ctx::Below(a), 0).at(at, &[]);
        let right = self.value(&right, Ctx::Below(b), 0).at(at, &[]);
        Some(Pair {
            left: a,
            right: b,
            terms: (left, right),
        })
    }
}
