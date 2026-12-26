//! A whole query: which event variables it has, what each condition of
//! `events` reads, the joins, `match`, `outcome`, `condition` and what comes
//! after them.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, Sign};
use vstd::prelude::*;

use super::clauses::written_of;
use super::compare::{Compare, grouped_fields};
use super::expr::{conjuncts_of, is_literal};
use super::fields::{self, Raw, Source};
use super::kinds::Typed;
use super::named::Named;
use super::{Ctx, Lowering, Matched, walk};
use crate::form::{Aggregate, Plan, Predicate, Term};

/// Whether there is nothing that reads or says what to read.
// unproved(pending #5246)
pub(super) fn is_empty(parts: &Query) -> bool {
    parts.events.is_empty()
        && parts.matched.is_empty()
        && parts.outcome.is_empty()
        && parts.condition.is_empty()
        && parts.dedup.is_empty()
        && parts.limit.is_empty()
        && !parts.limit_unsaid
        && parts.select.is_empty()
}

/// The expression a line says: of a `left join`, what it joins on.
// unproved(pending #5246)
pub(super) fn said(line: &Line) -> Option<&Part> {
    match &line.says {
        Says::Part(part) | Says::Outer(Some(part)) => Some(part),
        Says::Cross(_) | Says::Outer(None) => None,
    }
}

/// The comparison a line is, where no parentheses stand around it.
// unproved(pending #5246)
pub(super) fn assignment(line: &Line) -> Option<(&Part, Sign, &Part)> {
    match &line.says {
        Says::Part(Part {
            at,
            is: Kind::Compare(left, sign, right, _),
        }) if *at == line.at => Some((left, *sign, right)),
        _ => None,
    }
}

/// A condition of `events`, and the inputs it reads.
pub(super) struct Conjunct<'p> {
    pub(super) part: &'p Part,
    pub(super) reads: BTreeSet<usize>,
}

/// An equality between two inputs, the key of a join.
pub(super) struct Pair {
    pub(super) left: usize,
    pub(super) right: usize,
    pub(super) terms: (Term, Term),
}

/// The variable an expression is about, and how.
// unproved(pending #5246)
pub(super) fn counted(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(name) => Some((name.clone(), false)),
        Kind::Count(name) => Some((name.clone(), true)),
        _ => None,
    }
}

/// Whether a condition also holds where its variable has no event, as `#e = 0`,
/// `#e < 2` and `#e >= 0` do, and `$e` and `#e > 1` do not.
// unproved(pending #5246)
pub(super) fn part_of(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(_) | Kind::Count(_) => Some((counted(part)?.0, false)),
        Kind::Compare(left, sign, right, _) => compared_to_none(left, *sign, right, &|e| {
            counted(e).filter(|(_, count)| *count).map(|(n, _)| n)
        }),
        _ => None,
    }
}

/// The number that `named` finds the name of, in a comparison with a literal,
/// and whether the comparison holds of 0.
// unproved(pending #5246)
pub(super) fn compared_to_none(
    left: &Part,
    sign: Sign,
    right: &Part,
    named: &dyn Fn(&Part) -> Option<String>,
) -> Option<(String, bool)> {
    let op = Compare::read(sign);
    let number = |e: &Part| match e.is {
        Kind::Int(n) => Some(n),
        _ => None,
    };
    let (name, op, n) = match (named(left), number(right)) {
        (Some(name), Some(n)) => (name, op, n),
        _ => (named(right)?, op.swapped(), number(left)?),
    };
    let holds = match op {
        Compare::Eq => n == 0,
        Compare::Ne => n != 0,
        Compare::Lt => 0 < n,
        Compare::Le => 0 <= n,
        Compare::Gt => 0 > n,
        Compare::Ge => 0 >= n,
    };
    Some((name, holds))
}

/// The event variables, tables and bare fields a part reads, in order.
// unproved(pending #5246)
pub(super) fn variables_of(part: &Part, out: &mut Vec<(String, Option<Root0>)>) {
    for found in walk(part) {
        match &found.is {
            Kind::Field(Path { of, steps, .. }) => {
                out.push((of.clone(), root0(steps.first())));
            }
            Kind::Column(table, _) => {
                out.push((format!("%{table}"), Some(Root0::Table)));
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
    // unproved(pending #5246)
    pub(super) fn scan(&mut self, parts: &Query) {
        let mut found: Vec<(String, Option<Root0>)> = Vec::new();
        for part in parts.events.iter().filter_map(said) {
            variables_of(part, &mut found);
        }
        for part in parts
            .outcome
            .iter()
            .chain(&parts.condition)
            .filter_map(said)
        {
            variables_of(part, &mut found);
        }
        for part in parts.matched.iter().flat_map(|clause| &clause.by) {
            variables_of(part, &mut found);
        }
        for part in parts.dedup.iter().flat_map(|section| &section.of) {
            variables_of(part, &mut found);
        }
        for section in parts.select.iter().chain(&parts.unselect) {
            for e in &section.of {
                variables_of(e, &mut found);
            }
        }
        for (part, _) in parts.order.iter().flat_map(|order| &order.by) {
            variables_of(part, &mut found);
        }
        for line in &parts.events {
            if let Says::Cross(variables) = &line.says {
                for v in variables {
                    found.push((v.clone(), None));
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
    // unproved(pending #5246)
    pub(super) fn reads_of(&mut self, part: &Part) -> BTreeSet<usize> {
        let mut found = Vec::new();
        variables_of(part, &mut found);
        let mut reads: BTreeSet<usize> = found
            .iter()
            .filter_map(|(name, _)| self.input_named(name))
            .collect();
        for name in placeholder_names(part) {
            if let Some(found) = self.placeholders.get(&name)
                && !found.inputs.iter().any(|i| reads.contains(i))
                && let Some(first) = found.inputs.first()
            {
                reads.insert(*first);
            }
        }
        reads
    }

    pub(super) fn is_event_variable(&self, name: &str) -> bool {
        self.input_named(name).is_some()
    }
}

/// The variables an expression names that are not fields.
// unproved(pending #5246)
pub(super) fn placeholder_names(part: &Part) -> Vec<String> {
    walk(part)
        .filter_map(|p| match &p.is {
            Kind::Variable(name) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// The name of a bare `$x`.
// unproved(pending #5246)
pub(super) fn bare_variable(part: &Part) -> Option<String> {
    match &part.is {
        Kind::Variable(name) => Some(name.clone()),
        _ => None,
    }
}

/// What later stages have to know of a stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Stage {
    /// Its columns' types, by name.
    pub(super) columns: Named<Typed>,
    /// Its window, if it has one.
    pub(super) window: Option<Blocks>,
}

/// What a stage's window leaves of time.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Blocks {
    /// The seconds of a tumbling window, whose rows are each inside one block
    /// of a longer one.
    Apart(i64),
    /// Windows that overlap.
    Over,
}

impl Blocks {
    pub(super) const fn seconds(self) -> Option<i64> {
        match self {
            Self::Apart(seconds) => Some(seconds),
            Self::Over => None,
        }
    }
}

/// The plan of a query, whose parts `session` is told of as they are read, and
/// what a later stage has to know of it.
// unproved(pending #5246)
pub(super) fn assemble<'a>(l: &mut Lowering<'a, '_>, parts: &'a Query) -> (Plan, Stage) {
    l.scan(parts);
    l.read_setup(parts);
    let match_names = l.match_names(parts);
    for statement in &parts.outcome {
        if let Some(name) = assignment(statement).and_then(|(left, ..)| bare_variable(left)) {
            l.outcomes.insert(name);
        }
    }
    for (name, _) in &match_names {
        l.keys.insert(name.clone());
    }
    let events = l.events(parts);
    l.find_optional(parts);
    let mut rest = Rest::default();
    l.group_keys(parts, &match_names, &mut rest);
    let grouped = !rest.keys.is_empty() || l.aggregates(parts);
    l.rows = !grouped;
    let outcomes = l.outcome(parts, !rest.keys.is_empty(), grouped);
    let condition = l.condition(parts, grouped);
    let window = rest
        .window
        .as_ref()
        .map(|w| {
            if w.kind == WindowKind::Tumbling {
                Blocks::Apart(w.seconds)
            } else {
                Blocks::Over
            }
        })
        .or_else(|| {
            parts
                .matched
                .iter()
                .any(|m| m.window.is_some())
                .then_some(Blocks::Over)
        });
    let mut columns = l.defined.clone();
    for (name, expr) in &match_names {
        let typed = match expr {
            Some(expr) => l.typed(expr),
            None => l.typed_placeholder(name),
        };
        columns.insert(name.clone(), typed);
    }
    let plan = l.materialize(parts, events, rest, outcomes, condition, grouped);
    (plan, Stage { columns, window })
}

/// The inputs' filters, and the order in which they are joined.
pub(super) struct Events<'p> {
    pub(super) filters: Vec<Vec<Predicate>>,
    /// Columns that stand for placeholders, set on an input in this order.
    pub(super) bound: Vec<Vec<(String, Term, ByteSpan)>>,
    pub(super) pairs: Vec<Pair>,
    pub(super) wheres: Vec<Conjunct<'p>>,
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
}

impl Lowering<'_, '_> {
    /// The names `match` groups by, with the expression that reads each.
    ///
    /// A field has its path for a name, after its event variable where `match`
    /// has the same path of another one too.
    // unproved(pending #5246)
    pub(super) fn match_names<'p>(&mut self, parts: &'p Query) -> Vec<(String, Option<&'p Part>)> {
        let fields: BTreeSet<(&str, String)> = (parts.matched.iter())
            .flat_map(|clause| &clause.by)
            .filter_map(|field| match &field.is {
                Kind::Field(path) => Some((path.of.as_str(), written_of(path))),
                _ => None,
            })
            .collect();
        for (of, path) in &fields {
            let shared = fields.iter().filter(|(_, other)| other == path).count() > 1;
            self.matched.push(Matched {
                of: (*of).to_owned(),
                path: path.clone(),
                column: if shared && !of.is_empty() {
                    format!("{of}.{path}")
                } else {
                    path.clone()
                },
            });
        }
        let mut out: Vec<(String, Option<&Part>)> = Vec::new();
        for clause in &parts.matched {
            for field in &clause.by {
                let (name, expr) = match &field.is {
                    Kind::Variable(name) => (name.clone(), None),
                    Kind::Field(path) => match self.grouped_by(path) {
                        Some(column) => (column.to_owned(), Some(field)),
                        None => continue,
                    },
                    _ => continue,
                };
                if !out.iter().any(|(n, _)| *n == name) {
                    out.push((name, expr));
                }
            }
        }
        out
    }

    /// The column of the groups that has the value of a field, where `match`
    /// groups by it.
    // unproved(pending #5246)
    pub(super) fn grouped_by(&self, path: &Path) -> Option<&str> {
        let written = written_of(path);
        let mut fields = self.matched.iter();
        fields
            .find(|field| field.of == path.of && field.path == written)
            .map(|field| field.column.as_str())
    }

    /// The conditions of `events`, sorted into filters, keys and the rest.
    // unproved(pending #5246)
    pub(super) fn events<'p>(&mut self, parts: &'p Query) -> Events<'p> {
        let mut out = Events {
            filters: self.inputs.iter().map(|_| Vec::new()).collect(),
            bound: self.inputs.iter().map(|_| Vec::new()).collect(),
            pairs: Vec::new(),
            wheres: Vec::new(),
        };
        let mut conjuncts: Vec<&Part> = Vec::new();
        for statement in &parts.events {
            match &statement.says {
                Says::Cross(_) => {
                    self.session.stage(statement.at);
                    self.session.leave_out(
                        statement.at,
                        "a join with no keys is made of the inputs this names",
                    );
                }
                // The whole query is a box: `Lowering::refused`.
                Says::Outer(_) => self.session.stage(statement.at),
                // The lines of a section are one `and`, so an `and` written on
                // one of them is a part of the same chain.
                Says::Part(expr) => conjuncts.extend(conjuncts_of(expr)),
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
            let mut reads = self.reads_of(expr);
            // `ip` and the like stand for fields without a variable.
            if walk(expr).any(|p| matches!(&p.is, Kind::Word(w) if grouped_fields(w).is_some())) {
                reads.extend(self.input_named(""));
            }
            match reads.len() {
                0 | 1 => {
                    let input = reads.first().copied().unwrap_or(0);
                    let made = self.truth(expr, Ctx::Below(input), 0);
                    if let Some(filters) = out.filters.get_mut(input) {
                        filters.push(made);
                    }
                }
                _ => {
                    if let Some(pair) = self.pair_of(expr) {
                        out.pairs.push(pair);
                    } else {
                        out.wheres.push(Conjunct { part: expr, reads });
                    }
                }
            }
        }
        out
    }

    /// Binds placeholders: `$x = $e.field`. Which conditions did that.
    // unproved(pending #5246)
    pub(super) fn definitions(&mut self, conjuncts: &[&Part], out: &mut Events) -> Vec<bool> {
        let mut used = vec![false; conjuncts.len()];
        // What each may define, by what: read once, as a chain of definitions
        // written backwards takes a turn for each.
        let mut sides: Vec<(usize, String, &Part, Vec<String>)> = Vec::new();
        for (n, conjunct) in conjuncts.iter().enumerate() {
            let Kind::Compare(left, Sign::Eq, right, false) = &conjunct.is else {
                continue;
            };
            for (side, other) in [(left, right), (right, left)] {
                let Some(name) = bare_variable(side) else {
                    continue;
                };
                let by = placeholder_names(other);
                if self.is_event_variable(&name)
                    || self.outcomes.contains(&name)
                    || is_literal(other)
                    || by.contains(&name)
                {
                    continue;
                }
                sides.push((n, name, other, by));
            }
        }
        loop {
            let mut progress = false;
            for (n, name, other, by) in &sides {
                let known =
                    |x: &String| self.placeholders.contains_key(x) || self.outcomes.contains(x);
                if used.get(*n).copied().unwrap_or(true) || !by.iter().all(known) {
                    continue;
                }
                let reads = self.reads_of(other);
                if reads.len() != 1 {
                    continue;
                }
                let (Some(input), Some(conjunct)) = (reads.first().copied(), conjuncts.get(*n))
                else {
                    continue;
                };
                let held = self.placeholders.get(name).cloned().unwrap_or_default();
                if held.inputs.contains(&input) {
                    continue;
                }
                let made = !matches!(other.is, Kind::Field(_)) && bare_variable(other).is_none();
                let zero = match &other.is {
                    Kind::Field(_) => self.locate(other).map(|(_, p)| p.zero),
                    _ => bare_variable(other)
                        .and_then(|x| self.placeholders.get(&x))
                        .and_then(|p| p.zero.clone()),
                };
                let typed = self.typed(other);
                let value = self.value(other, Ctx::Below(input), 0);
                let at = conjunct.at;
                if let Some(bound) = out.bound.get_mut(input) {
                    bound.push((format!("$ph.{name}"), value, at));
                }
                let entry = self.placeholders.or_default(name.clone());
                entry.inputs.push(input);
                entry.made |= made;
                entry.typed.get_or_insert(typed);
                if entry.zero.is_none() {
                    entry.zero = zero;
                }
                if let Some(u) = used.get_mut(*n) {
                    *u = true;
                }
                progress = true;
            }
            if !progress {
                return used;
            }
        }
    }

    /// An equality between two inputs, which is a key of their join.
    // unproved(pending #5246)
    pub(super) fn pair_of(&mut self, expr: &Part) -> Option<Pair> {
        let Kind::Compare(left, Sign::Eq, right, false) = &expr.is else {
            return None;
        };
        if self.search {
            return None;
        }
        let (a, b) = (self.reads_of(left), self.reads_of(right));
        let (&[a], &[b]) = (
            a.into_iter().collect::<Vec<_>>().as_slice(),
            b.into_iter().collect::<Vec<_>>().as_slice(),
        ) else {
            return None;
        };
        if a == b {
            return None;
        }
        let at = self.session.place(expr.at);
        // A key is read over the columns that each side of the join has.
        let left = self.value(left, Ctx::Above, 0).at(at, &[]);
        let right = self.value(right, Ctx::Above, 0).at(at, &[]);
        Some(Pair {
            left: a,
            right: b,
            terms: (left, right),
        })
    }
}
