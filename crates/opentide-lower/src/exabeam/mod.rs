//! The Exabeam Query Language of New-Scale as a module (#4921): a correlation
//! rule's sequence query, or a search with its pipes.
//!
//! What each construct means is in `data/catalogs/exabeam/mir/profile.toml`,
//! with the page that says it, and where no page does, the value is open.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

mod filter;
mod stages;
mod value;

use std::collections::HashMap;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_exabeam::ast::{self, Expr, Part, Query};
use opentide_exabeam::check::check;
use opentide_exabeam::{Profile as Runs, SyntaxNode, syntax_tree};
use opentide_parse::ast::AstNode;

use crate::form::{Argument, Boxed, From, Keys, Limit, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::{BoxRows, Clock, Truth};

use filter::{operands, ungroup};
use value::Column;

/// The events a query reads.
const SOURCE: &str = "events";
/// The results a search returns through the API where it states no `LIMIT`.
const DEFAULT_ROWS: u32 = 3000;
/// The rows a context table may have.
const TABLE_ROWS: u32 = 100_000;
/// The days a search with a pipe reads.
const PIPE_DAYS: u32 = 7;
/// The days a lookup in a context table reads.
const TABLE_DAYS: u32 = 90;

/// The profile, `data/catalogs/exabeam/mir/profile.toml`.
///
/// # Errors
///
/// What is wrong with its text, which a test keeps from happening.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[opentide_dataset::text!(
            "data/catalogs/exabeam/mir/profile.toml"
        )])
    });
    PROFILE.as_ref()
}

/// A lowering of one query.
struct Lowering<'q> {
    session: Session<'q>,
    profile: &'static Profile,
    query: &'q str,
    /// The field of the `FOREACH` being lowered.
    each: Option<String>,
    /// How many chains have been left open between `AND` and `OR`.
    adjacent: usize,
    /// The columns a stage gave the result at hand, by their names in lower
    /// case.
    names: HashMap<String, Column>,
    /// Whether the result at hand has the columns of a `SELECT` only, so that
    /// nobody says what a name not in `names` gives.
    closed: bool,
    /// The context tables read, with the column and the place each is first
    /// read at.
    tables: Vec<(String, Option<String>, ByteSpan)>,
    /// The sort that waits for a `keep`.
    order: Option<stages::Sorted>,
    /// The name `AS` gave the result at hand, and where.
    named: Option<(String, ByteSpan)>,
    /// Whether the last statement states a `LIMIT`.
    limited: bool,
}

fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(range.start().into(), range.end().into())
}

fn events() -> Plan {
    Plan::source(&[SOURCE.to_owned()]).clock(Clock::Time)
}

/// Where a query the parser does not read stops.
fn unreadable(query: &str, runs: Runs) -> Refused {
    let findings = check(query, runs).findings;
    match findings
        .iter()
        .find(|f| !opentide_exabeam::is_warning(f.code))
    {
        Some(first) => Refused::Syntax(
            Some(ByteSpan::new(first.start, first.end)),
            first.message.clone(),
        ),
        None => Refused::Syntax(None, "the query does not parse".to_owned()),
    }
}

/// Lowers a query: a correlation rule's (`Runs::Rule`), which is a filter, or
/// a search (`Runs::Search`).
///
/// # Errors
///
/// [`Refused`] for a text the parser does not read, for a rule with no query,
/// and for one too long to say places in.
pub fn lower(query: &str, runs: Runs) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    if u32::try_from(query.len()).is_err() {
        return Err(Refused::Long);
    }
    let written = query.trim_start();
    if written.is_empty() {
        // An empty search returns every event; a rule needs a query.
        if runs == Runs::Rule {
            return Err(Refused::Empty);
        }
    } else if written.starts_with('/') {
        let at = query.len() - written.len();
        return Err(Refused::Syntax(
            Some(ByteSpan::new(at, at + 1)),
            "a query cannot start with `/`".to_owned(),
        ));
    }
    let file = if written.is_empty() {
        None
    } else {
        let tree = syntax_tree(query).ok_or_else(|| unreadable(query, runs))?;
        Some(ast::SourceFile::cast(tree).ok_or_else(|| unreadable(query, runs))?)
    };
    let mut lowering = Lowering {
        session: Session::new(profile, query),
        profile,
        query,
        each: None,
        adjacent: 0,
        names: HashMap::new(),
        closed: false,
        tables: Vec::new(),
        order: None,
        named: None,
        limited: false,
    };
    let plan = lowering.file(file.as_ref(), runs);
    lowering.session.finish_boxing(plan)
}

/// The filter of a query that is nothing but one.
fn plain(file: &ast::SourceFile) -> bool {
    let mut queries = file.queries();
    match (queries.next(), queries.next()) {
        (None, _) => true,
        (Some(Query::Statement(statement)), None) if file.filter().is_none() => {
            let mut parts = statement.parts();
            matches!(parts.next(), Some(Part::Filter(_))) && parts.next().is_none()
        }
        _ => false,
    }
}

impl Lowering<'_> {
    fn text(&self, at: ByteSpan) -> &str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    fn placed(&self, predicate: Predicate, at: ByteSpan) -> Predicate {
        predicate.at(self.session.place(at), self.session.via())
    }

    fn placed_plan(&self, plan: Plan, at: ByteSpan) -> Plan {
        plan.at(self.session.place(at), self.session.via())
    }

    /// The column a name is, in the result at hand.
    fn column(&self, written: &str) -> Column {
        self.names
            .get(&written.to_ascii_lowercase())
            .cloned()
            .unwrap_or_else(|| {
                if self.closed {
                    Column::unsaid(written, &self.profile.unknown("not_selected"))
                } else {
                    Column::of_event(written)
                }
            })
    }

    /// Notes a context table a term reads.
    fn table(&mut self, table: &str, key: Option<&str>, at: ByteSpan) {
        if !self.tables.iter().any(|(t, ..)| t == table) {
            self.tables
                .push((table.to_owned(), key.map(str::to_owned), at));
        }
    }

    /// What the tree says it has of connectives and stages, told to the session
    /// before anything is made of it.
    fn outline(&mut self, root: &SyntaxNode) {
        for node in root.descendants() {
            let at = span(&node);
            if let Some(expr) = Expr::cast(node.clone()) {
                let what = match &expr {
                    Expr::AndExpression(_) => Some(Connective::All),
                    Expr::OrExpression(_) => Some(Connective::Any),
                    Expr::NotExpression(not) => {
                        if let Some(term) = not
                            .term()
                            .and_then(|term| Expr::cast(term.syntax().clone()))
                        {
                            let term = span(ungroup(term).syntax());
                            self.session.connective(at, Connective::Not, &[term]);
                        }
                        None
                    }
                    _ => None,
                };
                if let Some(what) = what
                    && !merged(&node, what)
                {
                    let parts: Vec<ByteSpan> = operands(&expr, what)
                        .iter()
                        .map(|part| span(part.expr.syntax()))
                        .collect();
                    self.session.connective(at, what, &parts);
                }
                continue;
            }
            let stage = match Part::cast(node.clone()) {
                // A filter inside a clause is the clause's.
                Some(Part::Filter(_)) => node
                    .parent()
                    .is_some_and(|p| Part::cast(p.clone()).is_none()),
                Some(_) => true,
                None => matches!(Query::cast(node.clone()), Some(Query::ForeachStatement(_))),
            };
            if stage {
                self.session.stage(at);
            }
        }
    }

    fn file(&mut self, file: Option<&ast::SourceFile>, runs: Runs) -> Plan {
        let all = ByteSpan::new(0, self.query.len());
        let mut plan = self.placed_plan(events(), all);
        if let Some(file) = file {
            self.outline(file.syntax());
            if runs == Runs::Rule && !plain(file) {
                // A rule's query is a filter: the advanced form is search's.
                let written = Term::text(self.query);
                let of = Boxed::new(
                    "advanced search",
                    Why::Unsupported,
                    vec![Argument::Of(written)],
                );
                let boxed = Plan::boxed(of, vec![plan], BoxRows::Any);
                return self.placed_plan(boxed, all);
            }
            let top = file.filter();
            if let Some(filter) = &top
                && let Some(expr) = filter.expr()
            {
                let at = span(filter.syntax());
                let meets = self.predicate(expr, 0);
                let filtered = plan.filter(meets);
                plan = self.placed_plan(filtered, at);
            }
            let queries: Vec<Query> = file.queries().collect();
            if queries.len() > 1 {
                self.session.bound(
                    "exabeam:pipe_days",
                    Limit::by(From::Engine, PIPE_DAYS),
                    "A search with a pipe reads at most 7 days.",
                );
            }
            plan = self.statements(plan, &queries, top.is_some());
            if let Some((_, named)) = self.named.take() {
                self.session.leave_out(named, "no FROM reads the name");
            }
        }
        plan = self.filled_tables(plan);
        if runs == Runs::Search && !self.limited {
            let rows = Limit::by(From::Default, DEFAULT_ROWS);
            let kept = self.kept(plan, rows, Keys::None);
            plan = self.placed_plan(kept, all);
        }
        self.forget_order();
        plan
    }

    /// "There must be at least one entry in the context table in order for
    /// search results to be returned."
    fn filled_tables(&mut self, mut plan: Plan) -> Plan {
        if self.tables.is_empty() {
            return plan;
        }
        self.session.bound(
            "exabeam:context_rows",
            Limit::by(From::Engine, TABLE_ROWS),
            "A context table of more rows cannot be used.",
        );
        self.session.bound(
            "exabeam:context_days",
            Limit::by(From::Engine, TABLE_DAYS),
            "A context table lookup reads at most 90 days.",
        );
        for (table, key, at) in std::mem::take(&mut self.tables) {
            let rows = Plan::reference(&table, key.into_iter().collect());
            let rows = self.placed_plan(rows, at);
            let count = self.counted(rows, at);
            let count = count.at(self.session.place(at), self.session.via());
            let filled = Predicate::test(
                count,
                crate::form::Op::Gt,
                vec![Term::constant(crate::form::Constant::Int(0))],
                Truth::False,
            )
            .from(From::Engine);
            let filled = self.placed(filled, at);
            let filtered = plan.filter(filled).from(From::Engine);
            plan = self.placed_plan(filtered, at);
        }
        plan
    }
}

/// Whether a chain is part of a chain of the same kind around it.
fn merged(node: &SyntaxNode, what: Connective) -> bool {
    let mut above = node.parent();
    while let Some(parent) = above {
        match Expr::cast(parent.clone()) {
            Some(Expr::Group(_)) => above = parent.parent(),
            Some(Expr::AndExpression(_)) => return what == Connective::All,
            Some(Expr::OrExpression(_)) => return what == Connective::Any,
            _ => return false,
        }
    }
    false
}
