//! The Exabeam Query Language of New-Scale as a module (#4921): a correlation
//! rule's sequence query, or a search with its pipes.
//!
//! What each construct means is in `data/catalogs/exabeam/mir/profile.toml`,
//! with the page that says it, and where no page does, the value is open.
//!
//! What is proved: the module of a query that is one filter gives an event exactly
//! when the filter finds it, as `meaning` defines that, for every query, event and
//! answer of Exabeam's; a search keeps as many of them as one gives. The statements
//! of a pipe (`stages`) are not proved yet (#5250). `docs/internal/proofs.md` lists
//! what is trusted.

pub mod column;
pub mod compared;
pub mod filter;
pub mod glyphs;
pub mod lookup;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod numbers;
pub mod patterns;
pub mod place;
mod stages;
pub mod texts;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_exabeam::ast::{self, Expr, Part, Query};
use opentide_exabeam::check::check;
use opentide_exabeam::reading::{self, Says, part};
use opentide_exabeam::{Profile as Runs, SyntaxNode, syntax_tree};
use opentide_parse::ast::AstNode;

use crate::form::{Argument, Boxed, From, Keys, Limit, Order, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::{BoxRows, Clock, KeepTies, PastKeep};

use column::Shown;
use lookup::{Table, filled, tables};
use place::{Lower, cuts};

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
    /// The columns a stage gave the result at hand.
    shown: Shown,
    /// The context tables read.
    tables: Vec<Table>,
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
    let session = Session::new(profile, query);
    let written = query.trim_start();
    if written.is_empty() {
        // An empty search returns every event; a rule needs a query.
        if runs == Runs::Rule {
            return Err(Refused::Empty);
        }
        return searched(session, query, runs, None, &[]);
    }
    if written.starts_with('/') {
        let at = query.len() - written.len();
        return Err(Refused::Syntax(
            Some(ByteSpan::new(at, at + 1)),
            "a query cannot start with `/`".to_owned(),
        ));
    }
    let tree = syntax_tree(query).ok_or_else(|| unreadable(query, runs))?;
    let file = ast::SourceFile::cast(tree).ok_or_else(|| unreadable(query, runs))?;
    let mut lowering = Lowering {
        session,
        profile,
        query,
        each: None,
        shown: Shown::default(),
        tables: Vec::new(),
        order: None,
        named: None,
        limited: false,
    };
    lowering.outline(file.syntax());
    if let Some(filter) = alone(&file) {
        let found = filter
            .expr()
            .map(|expr| (part(expr), span(filter.syntax())));
        if let Some((of, _)) = &found {
            tables(of, &mut lowering.tables);
        }
        lowering.table_bounds();
        let filter = found.as_ref().map(|(of, at)| (of, *at));
        return searched(lowering.session, query, runs, filter, &lowering.tables);
    }
    let plan = lowering.file(&file, runs);
    lowering.session.finish_boxing(plan)
}

/// The module of a query that is one filter, or none: the events that it finds, and
/// of a search as many as one gives.
fn searched(
    s: Session<'_>,
    query: &str,
    runs: Runs,
    filter: Option<(&reading::Part, ByteSpan)>,
    tables: &[Table],
) -> Result<Lowered, Refused> {
    let all = ByteSpan::new(0, query.len());
    let shown = Shown::default();
    let mut plan = events().at(s.place(all), s.via());
    if let Some((of, at)) = filter {
        let lower = Lower {
            s: &s,
            query,
            each: None,
            shown: &shown,
        };
        plan = plan
            .filter(lower.part(of, 0, None))
            .at(s.place(at), s.via());
    }
    for table in tables {
        plan = plan
            .filter(filled(&s, table))
            .from(From::Engine)
            .at(s.place(table.at), s.via());
    }
    if runs == Runs::Search {
        let rows = Limit::by(From::Default, DEFAULT_ROWS);
        plan = plan
            .keep(rows, Keys::None, Order::default())
            .past(PastKeep::Cut)
            .ties(KeepTies::Pick)
            .at(s.place(all), s.via());
    }
    s.finish_boxing(plan)
}

/// The filter of a query that is nothing but one.
fn alone(file: &ast::SourceFile) -> Option<ast::Filter> {
    let mut queries = file.queries();
    match (file.filter(), queries.next(), queries.next()) {
        (filter, None, _) => filter,
        (None, Some(Query::Statement(statement)), None) => {
            let mut parts = statement.parts();
            match (parts.next(), parts.next()) {
                (Some(Part::Filter(filter)), None) => Some(filter),
                _ => None,
            }
        }
        _ => None,
    }
}

impl Lowering<'_> {
    fn text(&self, at: ByteSpan) -> &str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    fn placed_plan(&self, plan: Plan, at: ByteSpan) -> Plan {
        plan.at(self.session.place(at), self.session.via())
    }

    /// The predicate of a filter in a statement.
    fn meets(&mut self, expr: Expr) -> Predicate {
        let of = part(expr);
        tables(&of, &mut self.tables);
        let lower = Lower {
            s: &self.session,
            query: self.query,
            each: self.each.as_deref(),
            shown: &self.shown,
        };
        lower.part(&of, 0, None)
    }

    /// What the tree says it has of connectives and stages, and the words of this
    /// language, told to the session before anything is made of it.
    fn outline(&mut self, root: &SyntaxNode) {
        for node in root.descendants() {
            let at = span(&node);
            if let Some(expr) = ast::Filter::cast(node.clone()).and_then(|filter| filter.expr()) {
                cuts(&mut self.session);
                connectives(&mut self.session, &part(expr));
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

    /// A query with more than a filter.
    fn file(&mut self, file: &ast::SourceFile, runs: Runs) -> Plan {
        let all = ByteSpan::new(0, self.query.len());
        let mut plan = self.placed_plan(events(), all);
        if runs == Runs::Rule {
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
            let meets = self.meets(expr);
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
        self.table_bounds();
        for table in std::mem::take(&mut self.tables) {
            let filtered = plan
                .filter(filled(&self.session, &table))
                .from(From::Engine);
            plan = self.placed_plan(filtered, table.at);
        }
        if !self.limited {
            let rows = Limit::by(From::Default, DEFAULT_ROWS);
            let kept = self.kept(plan, rows, Keys::None);
            plan = self.placed_plan(kept, all);
        }
        self.forget_order();
        plan
    }

    /// What a query that looks in a context table may read.
    fn table_bounds(&mut self) {
        if self.tables.is_empty() {
            return;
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
    }
}

/// Tells the session of every connective in a filter.
fn connectives(s: &mut Session<'_>, of: &reading::Part) {
    let (what, parts): (_, Vec<&reading::Part>) = match &of.says {
        Says::Or(parts) => (Connective::Any, parts.iter().collect()),
        Says::And(links) => (
            Connective::All,
            links.iter().map(|link| &link.part).collect(),
        ),
        Says::Not(part) => (Connective::Not, vec![&**part]),
        _ => return,
    };
    let places: Vec<ByteSpan> = parts.iter().map(|part| s.place(part.at)).collect();
    let at = s.place(of.at);
    s.connective(at, what, &places);
    for part in parts {
        connectives(s, part);
    }
}
