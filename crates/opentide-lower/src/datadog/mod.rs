//! Datadog's log search syntax, the query of a Cloud SIEM detection rule, as a
//! module of `specs/mir.md`: one filter over the events, its connectives as
//! the query writes them. What each form means, and what it rests on, is in
//! the profile, `data/catalogs/datadog/mir/profile.toml`. A rule's window,
//! groups and cases are the alert's and are not read here.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes
//! out of it is what `crate::seal` lets through

mod clause;
mod scan;
mod text;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_datadog::ast::{self, Expr};
use opentide_datadog::{AstNode, Profile as Surface};

use crate::form::{Argument, Boxed, Plan, Predicate, Term, Unknown, Value, Why, list};
use crate::profile::{Given, Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::Truth;

use self::clause::Target;

/// How deep in predicates a connective may be and still be lowered, `not`
/// counting two since it settles what it negates. What is deeper is a box. How
/// deep a module may nest is bounded: at this depth the deepest of these is 44
/// objects and lists deep. And the checker of `opentide-mir` takes a stack frame
/// or more for each predicate: a debug build overflows 1 MB a little above 20.
const DEEP: usize = 14;

static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
    Profile::read(&[opentide_dataset::text!(
        "data/catalogs/datadog/mir/profile.toml"
    )])
});

/// The profile the lowering follows.
///
/// # Errors
///
/// When the compiled-in text is no profile, which a test would show.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    PROFILE.as_ref()
}

/// A query as a module. `surface` says where it runs: a detection rule and a
/// log search differ in what a number with a time unit finds.
///
/// # Errors
///
/// When the query does not parse, holds no clause, or is too long.
pub fn lower(query: &str, surface: Surface) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    if u32::try_from(query.len()).is_err() {
        return Err(Refused::Long);
    }
    let tree = opentide_datadog::syntax_tree(query)
        .map_err(|(at, says)| Refused::Syntax(Some(at), says))?;
    let Some(expr) = tree.expr() else {
        return Err(Refused::Empty);
    };
    let expr = bare(expr);
    let mut lowering = Lowering {
        session: Session::new(profile, query),
        surface,
        query,
    };
    lowering.outline(expr.clone());
    let at = span(&expr);
    let meets = lowering.expr(expr, 0);
    let main = Plan::source(&["events".to_owned()])
        .filter(meets)
        .at(at, &[]);
    lowering.session.finish_boxing(main)
}

struct Lowering<'q> {
    session: Session<'q>,
    surface: Surface,
    query: &'q str,
}

/// One of several predicates, nobody says which.
fn one_of(why: &Unknown, candidates: Vec<Predicate>) -> Predicate {
    let false_ = || Predicate::literal(Truth::False);
    let of = candidates.into_iter().map(Value::json).collect();
    Predicate::open(why, false_(), false_()).with("open", list(of))
}

/// Where a node is.
fn span(of: &impl AstNode<Language = opentide_datadog::Lang>) -> ByteSpan {
    let at = of.syntax().text_range();
    ByteSpan::new(at.start().into(), at.end().into())
}

/// An expression without the parentheses around it.
fn bare(mut of: Expr) -> Expr {
    while let Expr::Group(group) = &of {
        match group.expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

/// The parts of a chain of one connective, in their order, whatever its
/// parentheses.
fn chain(first: Vec<Expr>, or: bool) -> Vec<Expr> {
    let mut left = first;
    left.reverse();
    let mut parts = Vec::new();
    while let Some(one) = left.pop() {
        let one = bare(one);
        let mut more: Vec<Expr> = match &one {
            Expr::OrExpr(of) if or => of.exprs().collect(),
            Expr::AndExpr(of) if !or => of.exprs().collect(),
            _ => {
                parts.push(one);
                continue;
            }
        };
        more.reverse();
        left.append(&mut more);
    }
    parts
}

impl Lowering<'_> {
    /// Says every connective of the tree, before anything is made of it.
    fn outline(&mut self, expr: Expr) {
        let mut left = vec![expr];
        while let Some(one) = left.pop() {
            let at = span(&one);
            match &one {
                Expr::OrExpr(of) => {
                    let parts = chain(of.exprs().collect(), true);
                    self.shape(at, Connective::Any, &parts);
                    left.extend(parts);
                }
                Expr::AndExpr(of) => {
                    let parts = chain(of.exprs().collect(), false);
                    self.shape(at, Connective::All, &parts);
                    left.extend(parts);
                }
                Expr::NotExpr(of) if of.plus_token().is_none() => {
                    if let Some(operand) = of.operand() {
                        let parts = [bare(operand)];
                        self.shape(at, Connective::Not, &parts);
                        left.extend(parts);
                    }
                }
                Expr::FieldClause(of) => self.outline_values(of),
                _ => {}
            }
        }
    }

    fn shape(&mut self, at: ByteSpan, what: Connective, parts: &[Expr]) {
        let of: Vec<ByteSpan> = parts
            .iter()
            .map(|part| self.session.place(span(part)))
            .collect();
        let at = self.session.place(at);
        self.session.connective(at, what, &of);
    }

    fn at(&self, meets: Predicate, at: ByteSpan) -> Predicate {
        meets.at(self.session.place(at), self.session.via())
    }

    fn term_at(&self, term: Term, at: ByteSpan) -> Term {
        term.at(self.session.place(at), self.session.via())
    }

    /// The text of a place, which is inside the query.
    fn source(&self, at: ByteSpan) -> &str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    /// A row of the profile with its arguments.
    fn row(&self, of: &str, name: &str, args: Vec<Term>) -> Option<Predicate> {
        let given: Vec<Given> = args
            .into_iter()
            .map(|term| Given { term, test: None })
            .collect();
        let filled = self.session.profile.row(of, name)?.fill(&given)?;
        Some(Predicate::from_json(filled))
    }

    /// Why a value is open, for one field of the query where that decides it.
    fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.session.profile.unknown(name);
        if let Some(field) = field {
            of.id = format!("{}:{field}", of.id);
        }
        of
    }

    /// A part nobody lowers: the query's own text, in a box.
    fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let written = self.term_at(Term::text(self.source(at)), at);
        let of = Boxed::new(name, why, vec![Argument::Of(written)]);
        let call = self.term_at(Term::boxed(of), at);
        self.at(Predicate::truth(call), at)
    }

    fn not(&self, of: Predicate, at: ByteSpan) -> Predicate {
        // A missing field fails a test, so what negates it takes the event.
        let settled = self.at(Predicate::settle(of), at);
        self.at(Predicate::not(settled), at)
    }

    fn expr(&mut self, of: Expr, depth: usize) -> Predicate {
        let at = span(&of);
        let connective = matches!(of, Expr::OrExpr(_) | Expr::AndExpr(_) | Expr::NotExpr(_));
        if connective && depth >= DEEP {
            return self.boxed("group", Why::Unsupported, at);
        }
        match of {
            Expr::OrExpr(of) => {
                let parts = chain(of.exprs().collect(), true);
                let parts = parts.into_iter().map(|p| self.expr(p, depth + 1)).collect();
                self.at(Predicate::some_of(parts), at)
            }
            Expr::AndExpr(of) => {
                let parts = chain(of.exprs().collect(), false);
                let parts = parts.into_iter().map(|p| self.expr(p, depth + 1)).collect();
                self.at(Predicate::all(parts), at)
            }
            Expr::NotExpr(of) => match of.operand() {
                Some(operand) if of.plus_token().is_none() => {
                    let operand = self.expr(bare(operand), depth + 2);
                    self.not(operand, at)
                }
                // No page says what `+` does.
                _ => self.boxed("+", Why::Closed, at),
            },
            Expr::MatchAll(_) => {
                let every = self
                    .row("syntax", "match_all", Vec::new())
                    .unwrap_or_else(|| Predicate::literal(Truth::True));
                self.at(every, at)
            }
            Expr::CidrCall(of) => self.cidr(&of, at),
            Expr::FieldClause(of) => self.clause(&of, at, depth),
            Expr::Term(_) => self.free(&scan::written(self.source(at)), false, at),
            Expr::Phrase(_) => self.free(&scan::written(self.source(at)), true, at),
            // Without a field there is nothing to compare.
            Expr::Comparison(_) => self.boxed("comparison", Why::Closed, at),
            Expr::Range(_) => self.boxed("range", Why::Closed, at),
            // `bare` took the parentheses; an empty group does not parse.
            Expr::Group(_) => self.boxed("group", Why::Closed, at),
        }
    }

    /// What a field's name stands for.
    fn target(&self, field: &ast::Field) -> (Target, bool) {
        let name = scan::plain(self.source(span_of_field(field)));
        match field {
            ast::Field::AllAttributes(_) => (Target::All, false),
            ast::Field::QuotedField(_) => (Target::column(&name), true),
            ast::Field::Attribute(_) | ast::Field::CalculatedField(_) | ast::Field::TagKey(_) => {
                (Target::column(&name), false)
            }
        }
    }
}

fn span_of_field(of: &ast::Field) -> ByteSpan {
    match of {
        ast::Field::Attribute(of) => span(of),
        ast::Field::CalculatedField(of) => span(of),
        ast::Field::TagKey(of) => span(of),
        ast::Field::AllAttributes(of) => span(of),
        ast::Field::QuotedField(of) => span(of),
    }
}
